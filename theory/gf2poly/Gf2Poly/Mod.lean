module

public import Gf2Poly.Ring

@[expose] public section

/-!
# Division with remainder in `F₂[x]`

`polyMod u f` is spec/curves/binary's remainder, word for word. For `f ≠ 0` of degree `m`, it has
degree below `m` and differs from `u` by a multiple of `f` (`polyMod_lt`, `polyMod_dvd`), and
these determine it (`polyMod_unique`). So it respects `^^^` and `clmul` (`polyMod_xor`,
`polyMod_clmul_polyMod`).
-/

namespace Spec.Gf2Poly

/-- The remainder of the binary polynomial `u` divided by `f`, as spec/curves/binary's `polyMod`. -/
def polyMod (u f : Nat) : Nat := go (bits u) u
where
  go : Nat → Nat → Nat
    | 0, u => u
    | fuel + 1, u =>
      if u < 2 ^ f.log2 then u
      else go fuel (clmul (u >>> f.log2) (f ^^^ 2 ^ f.log2) ^^^ u % 2 ^ f.log2)

/-! ## Divisibility -/

/-- `g` divides `a` in `F₂[x]`. -/
def PDvd (g a : Nat) : Prop := ∃ q, a = clmul q g

theorem PDvd.zero (g : Nat) : PDvd g 0 := ⟨0, by simp⟩

theorem PDvd.refl (g : Nat) : PDvd g g := ⟨1, by simp⟩

theorem PDvd.one (a : Nat) : PDvd 1 a := ⟨a, by simp⟩

theorem PDvd.xor {g a b : Nat} : PDvd g a → PDvd g b → PDvd g (a ^^^ b)
  | ⟨q, hq⟩, ⟨r, hr⟩ => ⟨q ^^^ r, by rw [hq, hr, xor_clmul]⟩

theorem PDvd.clmul_right {g a : Nat} (b : Nat) : PDvd g a → PDvd g (clmul a b)
  | ⟨q, hq⟩ => ⟨clmul q b, by rw [hq, clmul_assoc, clmul_comm g b, ← clmul_assoc]⟩

theorem PDvd.clmul_left {g b : Nat} (a : Nat) (h : PDvd g b) : PDvd g (clmul a b) := by
  rw [clmul_comm]; exact h.clmul_right a

theorem PDvd.trans {g h a : Nat} : PDvd g h → PDvd h a → PDvd g a
  | hg, ⟨q, hq⟩ => hq ▸ hg.clmul_left q

theorem PDvd.of_xor_left {g a b : Nat} (h : PDvd g (a ^^^ b)) (ha : PDvd g a) : PDvd g b := by
  have := ha.xor h
  rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this

theorem PDvd.shiftLeft {g a : Nat} (k : Nat) (h : PDvd g a) : PDvd g (a <<< k) := by
  rw [← clmul_two_pow]; exact h.clmul_right _

theorem PDvd.self_clmul (g q : Nat) : PDvd g (clmul q g) := ⟨q, rfl⟩

/-- A divisor of `a ≠ 0` has degree at most `deg a`. -/
theorem PDvd.log2_le {g a : Nat} (h : PDvd g a) (ha : a ≠ 0) : g ≠ 0 ∧ g.log2 ≤ a.log2 := by
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := by intro h; subst h; simp at ha
  have hg : g ≠ 0 := by intro h; subst h; simp at ha
  exact ⟨hg, by rw [(log2_clmul hq hg).1]; omega⟩

/-- A multiple of `g` of degree below `deg g` is `0`. -/
theorem PDvd.eq_zero_of_lt {g a : Nat} (h : PDvd g a) (ha : a < 2 ^ g.log2) : a = 0 := by
  apply Classical.byContradiction; intro ha0
  have := (h.log2_le ha0).2
  have := log2_lt_of_lt ha ha0
  omega

/-- The divisors of `1`. -/
theorem PDvd.eq_one {g : Nat} (h : PDvd g 1) : g = 1 := by
  have ⟨hg, hl⟩ := h.log2_le (by omega)
  have : g.log2 = 0 := by simp at hl; omega
  have := lt_of_log2_lt (show g.log2 < 1 by omega)
  omega

/-! ## The remainder -/

theorem low_lt {f : Nat} (hf : f ≠ 0) : f ^^^ 2 ^ f.log2 < 2 ^ f.log2 := xor_two_pow_log2_lt hf

theorem xor_low {f : Nat} : 2 ^ f.log2 ^^^ (f ^^^ 2 ^ f.log2) = f := by
  rw [Nat.xor_comm f, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem split_two_pow (u m : Nat) : u = (u >>> m) <<< m ^^^ u % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases h : i < m
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.not_lt.1 h, Nat.add_sub_cancel' (Nat.not_lt.1 h)]

theorem xor_xor_cancel (a b c : Nat) : a ^^^ c ^^^ (b ^^^ c) = a ^^^ b := by
  rw [Nat.xor_comm b c, Nat.xor_assoc, ← Nat.xor_assoc c, Nat.xor_self, Nat.zero_xor]

/-- One step of `polyMod`: `u = h xᵐ + l` and `h (f + xᵐ) + l` differ by `h f`. -/
theorem polyMod_step (f u : Nat) :
    u ^^^ (clmul (u >>> f.log2) (f ^^^ 2 ^ f.log2) ^^^ u % 2 ^ f.log2) =
      clmul (u >>> f.log2) f := by
  have hs : u = clmul (u >>> f.log2) (2 ^ f.log2) ^^^ u % 2 ^ f.log2 := by
    rw [clmul_two_pow]; exact split_two_pow u f.log2
  generalize u >>> f.log2 = h at hs ⊢
  generalize u % 2 ^ f.log2 = l at hs ⊢
  subst hs
  rw [xor_xor_cancel, ← clmul_xor, xor_low]

theorem polyMod_go_spec {f : Nat} (hf : f ≠ 0) :
    ∀ fuel u, u < 2 ^ (f.log2 + fuel) →
      polyMod.go f fuel u < 2 ^ f.log2 ∧ PDvd f (u ^^^ polyMod.go f fuel u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    exact ⟨hu, show PDvd f (u ^^^ u) by rw [Nat.xor_self]; exact PDvd.zero f⟩
  | succ fuel ih =>
    intro u hu
    unfold polyMod.go
    split
    · next h => exact ⟨h, by rw [Nat.xor_self]; exact PDvd.zero f⟩
    · next h =>
      have hlow := low_lt hf
      have hh : u >>> f.log2 < 2 ^ (fuel + 1) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; exact hu
      have hc : clmul (u >>> f.log2) (f ^^^ 2 ^ f.log2) < 2 ^ (f.log2 + fuel) := by
        rcases Nat.eq_zero_or_pos f.log2 with h0 | h0
        · have : f ^^^ 2 ^ f.log2 = 0 := by rw [h0] at hlow ⊢; omega
          rw [this, clmul_zero]; exact Nat.two_pow_pos _
        · have := clmul_lt (b := f.log2 - 1) hh (by rw [Nat.sub_add_cancel h0]; exact hlow)
          rwa [show fuel + 1 + (f.log2 - 1) = f.log2 + fuel by omega] at this
      have hl : u % 2 ^ f.log2 < 2 ^ (f.log2 + fuel) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨h1, h2⟩ := ih _ (Nat.xor_lt_two_pow hc hl)
      refine ⟨h1, ?_⟩
      have := (PDvd.self_clmul f (u >>> f.log2)).xor h2
      rwa [← polyMod_step, Nat.xor_assoc, ← Nat.xor_assoc _ _ (polyMod.go f fuel _),
        Nat.xor_self, Nat.zero_xor] at this

theorem polyMod_spec {f : Nat} (hf : f ≠ 0) (u : Nat) :
    polyMod u f < 2 ^ f.log2 ∧ PDvd f (u ^^^ polyMod u f) :=
  polyMod_go_spec hf _ u (Nat.lt_of_lt_of_le (lt_two_pow_bits u)
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem polyMod_lt {f : Nat} (hf : f ≠ 0) (u : Nat) : polyMod u f < 2 ^ f.log2 :=
  (polyMod_spec hf u).1

theorem polyMod_dvd {f : Nat} (hf : f ≠ 0) (u : Nat) : PDvd f (u ^^^ polyMod u f) :=
  (polyMod_spec hf u).2

/-- The remainder is the only polynomial of degree below `m` that differs from `u` by a multiple
of `f`. -/
theorem polyMod_unique {f u r : Nat} (hf : f ≠ 0) (hr : r < 2 ^ f.log2) (h : PDvd f (u ^^^ r)) :
    polyMod u f = r := by
  have h2 := (polyMod_dvd hf u).xor h
  rw [Nat.xor_comm u, Nat.xor_assoc, ← Nat.xor_assoc u, Nat.xor_self, Nat.zero_xor] at h2
  have := h2.eq_zero_of_lt (Nat.xor_lt_two_pow (polyMod_lt hf u) hr)
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (Nat.testBit · i) this
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  revert this; cases (polyMod u f).testBit i <;> cases r.testBit i <;> simp

theorem polyMod_unique' {f u q r : Nat} (hf : f ≠ 0) (hr : r < 2 ^ f.log2)
    (h : u ^^^ r = clmul q f) : polyMod u f = r :=
  polyMod_unique hf hr ⟨q, h⟩

/-- Polynomials that differ by a multiple of `f` have the same remainder. -/
theorem polyMod_congr {f u v : Nat} (hf : f ≠ 0) (h : PDvd f (u ^^^ v)) :
    polyMod u f = polyMod v f := by
  apply polyMod_unique hf (polyMod_lt hf v)
  have := h.xor (polyMod_dvd hf v)
  rwa [Nat.xor_assoc, ← Nat.xor_assoc v, Nat.xor_self, Nat.zero_xor] at this

theorem polyMod_of_lt {f u : Nat} (hf : f ≠ 0) (hu : u < 2 ^ f.log2) : polyMod u f = u :=
  polyMod_unique hf hu (by rw [Nat.xor_self]; exact PDvd.zero f)

theorem polyMod_eq_zero_iff {f u : Nat} (hf : f ≠ 0) : polyMod u f = 0 ↔ PDvd f u := by
  constructor
  · intro h; have := polyMod_dvd hf u; rwa [h, Nat.xor_zero] at this
  · intro h; exact polyMod_unique hf (Nat.two_pow_pos _) (by rw [Nat.xor_zero]; exact h)

theorem polyMod_polyMod {f : Nat} (hf : f ≠ 0) (u : Nat) : polyMod (polyMod u f) f = polyMod u f :=
  polyMod_of_lt hf (polyMod_lt hf u)

theorem dvd_polyMod_xor {f : Nat} (hf : f ≠ 0) (u : Nat) : PDvd f (polyMod u f ^^^ u) := by
  rw [Nat.xor_comm]; exact polyMod_dvd hf u

theorem polyMod_xor {f : Nat} (hf : f ≠ 0) (u v : Nat) :
    polyMod (u ^^^ v) f = polyMod u f ^^^ polyMod v f := by
  apply polyMod_unique hf (Nat.xor_lt_two_pow (polyMod_lt hf u) (polyMod_lt hf v))
  have := (polyMod_dvd hf u).xor (polyMod_dvd hf v)
  rwa [show ∀ a b c d : Nat, a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) by
    intro a b c d; ac_rfl] at this

/-- `x ≡ y (mod f)` gives `x z ≡ y z (mod f)`. -/
theorem PDvd.clmul_congr {f x y : Nat} (z : Nat) (h : PDvd f (x ^^^ y)) :
    PDvd f (clmul x z ^^^ clmul y z) := by
  rw [← xor_clmul]; exact h.clmul_right z

theorem polyMod_clmul_polyMod {f : Nat} (hf : f ≠ 0) (u v : Nat) :
    polyMod (clmul (polyMod u f) (polyMod v f)) f = polyMod (clmul u v) f := by
  apply polyMod_congr hf
  have h1 := (dvd_polyMod_xor hf u).clmul_congr (polyMod v f)
  have h2 := (dvd_polyMod_xor hf v).clmul_congr u
  rw [clmul_comm (polyMod v f), clmul_comm v] at h2
  have := h1.xor h2
  rwa [Nat.xor_assoc, ← Nat.xor_assoc (clmul u (polyMod v f)), Nat.xor_self, Nat.zero_xor] at this

theorem polyMod_clmul_polyMod_left {f : Nat} (hf : f ≠ 0) (u v : Nat) :
    polyMod (clmul (polyMod u f) v) f = polyMod (clmul u v) f := by
  rw [← polyMod_clmul_polyMod hf, polyMod_polyMod hf, polyMod_clmul_polyMod hf]

theorem polyMod_clmul_polyMod_right {f : Nat} (hf : f ≠ 0) (u v : Nat) :
    polyMod (clmul u (polyMod v f)) f = polyMod (clmul u v) f := by
  rw [← polyMod_clmul_polyMod hf, polyMod_polyMod hf, polyMod_clmul_polyMod hf]

theorem polyMod_one {f : Nat} (hf : 1 ≤ f.log2) : polyMod 1 f = 1 :=
  polyMod_of_lt (by intro h; subst h; simp at hf)
    (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by omega) hf))

end Spec.Gf2Poly
