module

public import Gf2Poly.Mod

@[expose] public section

/-!
# Irreducible polynomials, and spec/curves/binary's inverse

`euclid` is spec/curves/binary's extended Euclidean algorithm, word for word. For `a` coprime to `f`
it returns an inverse of `a` modulo `f` (`euclid_spec`); every nonzero `a` of degree below
`deg f` is coprime to an irreducible `f`, so `F₂[x]/(f)` is then a field (`inv_spec`).
-/

namespace Spec.Gf2Poly

/-- `f` is irreducible: of degree at least `1`, and its only divisors are `1` and itself (`1` is
the only unit of `F₂[x]`). -/
def Irreducible (f : Nat) : Prop := 1 ≤ f.log2 ∧ ∀ d, PDvd d f → d = 1 ∨ d = f

/-- `u` and `v` have no common divisor but `1`. -/
def Coprime (u v : Nat) : Prop := ∀ d, PDvd d u → PDvd d v → d = 1

theorem Irreducible.ne_zero {f : Nat} (h : Irreducible f) : f ≠ 0 := by
  intro h0; have := h.1; rw [h0] at this; simp at this

/-- A nonzero polynomial of degree below an irreducible `f` is coprime to `f`. -/
theorem Irreducible.coprime {f a : Nat} (hf : Irreducible f) (ha : a ≠ 0) (hlt : a < 2 ^ f.log2) :
    Coprime a f := by
  intro d hda hdf
  rcases hf.2 d hdf with h | h
  · exact h
  · subst h; exact absurd (hda.eq_zero_of_lt hlt) ha

/-- `g₁` once `u = 1`, as spec/curves/binary's `euclid`. -/
def euclid : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, g₁, _ => g₁
  | fuel + 1, u, v, g₁, g₂ =>
    if u ≤ 1 then g₁
    else if u.log2 < v.log2 then euclid fuel v u g₂ g₁
    else
      let j := u.log2 - v.log2
      euclid fuel (u ^^^ (v <<< j)) v (g₁ ^^^ (g₂ <<< j)) g₂

/-- What each step of `euclid` keeps, for the inverse of `a` modulo `f`: `u ≡ g₁ a` and
`v ≡ g₂ a`, `deg v ≥ 1`, and `u`, `v` coprime. -/
structure EuclidInv (f a u v g₁ g₂ : Nat) : Prop where
  hu : PDvd f (clmul g₁ a ^^^ u)
  hv : PDvd f (clmul g₂ a ^^^ v)
  two_le : 2 ≤ v
  coprime : Coprime u v

theorem one_le_log2 {n : Nat} (h : 2 ≤ n) : 1 ≤ n.log2 := by
  apply Classical.byContradiction; intro h'
  have := lt_of_log2_lt (show n.log2 < 1 by omega); omega

/-- Two polynomials of the same degree differ by one of lower degree. -/
theorem xor_lt_of_log2_eq {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.log2 = b.log2) :
    a ^^^ b < 2 ^ a.log2 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases Nat.lt_or_eq_of_le hi with hi | hi
  · rw [Nat.testBit_lt_two_pow (lt_of_log2_lt hi),
      Nat.testBit_lt_two_pow (lt_of_log2_lt (show b.log2 < i by omega))]; rfl
  · subst hi; rw [Nat.testBit_log2 ha, h, Nat.testBit_log2 hb]; rfl

theorem EuclidInv.u_ne_zero {f a u v g₁ g₂ : Nat} (h : EuclidInv f a u v g₁ g₂) : u ≠ 0 := by
  intro hu; subst hu
  have := h.coprime v (PDvd.zero v) (PDvd.refl v)
  have := h.two_le; omega

theorem EuclidInv.swap {f a u v g₁ g₂ : Nat} (h : EuclidInv f a u v g₁ g₂) (hu : 2 ≤ u) :
    EuclidInv f a v u g₂ g₁ :=
  ⟨h.hv, h.hu, hu, fun d h1 h2 => h.coprime d h2 h1⟩

/-- The step that cancels the leading term of `u` keeps the invariant and lowers `deg u`. -/
theorem EuclidInv.reduce {f a u v g₁ g₂ : Nat} (h : EuclidInv f a u v g₁ g₂) (hu : 2 ≤ u)
    (hle : v.log2 ≤ u.log2) :
    EuclidInv f a (u ^^^ (v <<< (u.log2 - v.log2))) v (g₁ ^^^ (g₂ <<< (u.log2 - v.log2))) g₂ ∧
      (u ^^^ (v <<< (u.log2 - v.log2))).log2 < u.log2 := by
  have hv0 : v ≠ 0 := by have := h.two_le; omega
  generalize hj : u.log2 - v.log2 = j
  have hw0 : v <<< j ≠ 0 := by
    rw [← clmul_two_pow]; exact clmul_ne_zero hv0 (Nat.ne_of_gt (Nat.two_pow_pos j))
  have hwl : (v <<< j).log2 = u.log2 := by
    rw [← clmul_two_pow, (log2_clmul hv0 (Nat.ne_of_gt (Nat.two_pow_pos j))).1, Nat.log2_two_pow]
    omega
  refine ⟨⟨?_, h.hv, h.two_le, ?_⟩, ?_⟩
  · have := h.hu.xor (h.hv.shiftLeft j)
    rwa [shiftLeft_xor, ← shiftLeft_clmul, show ∀ a b c d : Nat,
      a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) by intro a b c d; ac_rfl, ← xor_clmul] at this
  · intro d h1 h2
    apply h.coprime d _ h2
    have := h1.xor (h2.shiftLeft j)
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  · have hlt := xor_lt_of_log2_eq (by omega) hw0 hwl.symm
    have h1 := one_le_log2 hu
    by_cases h0 : u ^^^ v <<< j = 0
    · rw [h0]; simp; omega
    · exact log2_lt_of_lt hlt h0

/-- `euclid` returns an inverse of `a` modulo `f`, given enough fuel. -/
theorem euclid_spec {f a : Nat} :
    ∀ M fuel u v g₁ g₂, u.log2 + v.log2 = M → EuclidInv f a u v g₁ g₂ →
      (2 * M + 2 ≤ fuel ∨ (2 * M + 1 ≤ fuel ∧ v.log2 ≤ u.log2)) →
      PDvd f (clmul (euclid fuel u v g₁ g₂) a ^^^ 1) := by
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
    -- The step that cancels the leading term of `u`, from a state of measure `M`.
    have red : ∀ fuel u v g₁ g₂, u.log2 + v.log2 = M → EuclidInv f a u v g₁ g₂ → 2 ≤ u →
        v.log2 ≤ u.log2 → 2 * M ≤ fuel →
        PDvd f (clmul (euclid fuel (u ^^^ (v <<< (u.log2 - v.log2))) v
          (g₁ ^^^ (g₂ <<< (u.log2 - v.log2))) g₂) a ^^^ 1) := by
      intro fuel u v g₁ g₂ hM hinv hu hle hfuel
      obtain ⟨hinv', hlt⟩ := hinv.reduce hu hle
      exact ih _ (by omega) fuel _ _ _ _ rfl hinv' (.inl (by omega))
    intro fuel u v g₁ g₂ hM hinv hfuel
    match fuel, hfuel with
    | 0, hfuel => omega
    | fuel + 1, hfuel =>
      unfold euclid
      split
      · next hu1 =>
        have := hinv.u_ne_zero
        have hu : u = 1 := by omega
        subst hu; exact hinv.hu
      · next hu1 =>
        split
        · next hlt =>
          -- Swap, then cancel the leading term of `v`.
          have hinv' := hinv.swap (by omega)
          match fuel, hfuel with
          | 0, hfuel => omega
          | fuel + 1, hfuel =>
            unfold euclid
            have hv2 := hinv.two_le
            simp only [show ¬ v ≤ 1 by omega, show ¬ v.log2 < u.log2 by omega, ↓reduceIte]
            exact red fuel v u g₂ g₁ (by omega) hinv' hv2 (by omega) (by omega)
        · next hle =>
          exact red fuel u v g₁ g₂ hM hinv (by omega) (by omega) (by omega)

/-- For an irreducible `f`, `euclid` with spec/curves/binary's fuel inverts every nonzero `a` of
degree below `deg f`. -/
theorem inv_spec {f a : Nat} (hf : Irreducible f) (ha : a ≠ 0) (hlt : a < 2 ^ f.log2) :
    polyMod (clmul a (polyMod (euclid (4 * bits f) a f 1 0) f)) f = 1 := by
  have hf0 := hf.ne_zero
  have h2 : 2 ≤ f := by
    have := Nat.log2_self_le hf0
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hf.1
    simp at this; omega
  have hinv : EuclidInv f a a f 1 0 :=
    ⟨(by rw [one_clmul, Nat.xor_self]; exact PDvd.zero f),
      (by rw [zero_clmul, Nat.zero_xor]; exact PDvd.refl f), h2, hf.coprime ha hlt⟩
  have hal := log2_lt_of_lt hlt ha
  have := euclid_spec _ (4 * bits f) a f 1 0 rfl hinv (.inl (by
    unfold bits; simp only [hf0, ↓reduceIte]; omega))
  rw [polyMod_clmul_polyMod_right hf0, clmul_comm, polyMod_congr hf0 this, polyMod_one hf.1]

end Spec.Gf2Poly
