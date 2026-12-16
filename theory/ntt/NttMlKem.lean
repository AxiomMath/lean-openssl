module

public import Ntt

@[expose] public section

/-!
# ML-KEM's NTT, correct for every input

The kernel checks only finitely many facts about the roots, by `decide` on
natural numbers; the rest is the generic algebra of `Ntt`.
-/

namespace Spec.Ntt.MlKem

open Spec.PrimeField Spec.Ntt Lean.Grind

/-- FIPS 203's `q`. -/
def q : Nat := 3329

instance : NeZero q := ⟨by decide⟩

/-- `Z_q`. -/
abbrev F := GF q

/-- FIPS 203 §2.3's `BitRev₇`. -/
def bitRev7 (i : Nat) : Nat := (List.range 7).foldl (fun acc b => acc * 2 + (i >>> b) % 2) 0

/-- Algorithm 9's roots, `ζ^BitRev₇(i)` for `i < 128` (Appendix A). -/
def zetas : List F := (List.range 128).map fun i => ((17 ^ bitRev7 i : Nat) : F)

/-- Algorithm 11's `γᵢ = ζ^(2·BitRev₇(i) + 1)`. -/
def gammas : List F := (List.range 128).map fun i => ((17 ^ (2 * bitRev7 i + 1) : Nat) : F)

/-- Algorithm 10's roots for `i = 127, …, 1`, after a dummy entry, negated because `invNttBlock`
computes `ζ'·(a − b)` where Algorithm 10 computes `ζ·(b − a)`. -/
def izetas : List F := 1 :: (List.range 127).map fun j => -(zetas.getD (127 - j) 0)

/-- `128⁻¹ mod q`. -/
def ninv : F := ((3303 : Nat) : F)

theorem zetas_getD {i : Nat} (h : i < 128) : zetas.getD i 0 = ((17 ^ bitRev7 i : Nat) : F) := by
  simp [zetas, List.getD_eq_getElem?_getD, h]

theorem gammas_getD {i : Nat} (h : i < 128) :
    gammas.getD i 0 = ((17 ^ (2 * bitRev7 i + 1) : Nat) : F) := by
  simp [gammas, List.getD_eq_getElem?_getD, h]

theorem length_gammas : gammas.length = 128 := by simp [gammas]

theorem getD_drop (l : List F) (n j : Nat) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## Finitely many facts about the roots, on natural numbers -/

/-- At the layer with blocks of `4k` coefficients, leaf `t`'s `γₜ^k` is the
root of its block, negated for the second half (`(t / k) % 2 = 1`). -/
def rootOk (k : Nat) : Bool := (List.range 128).all fun t =>
  let P := 17 ^ ((2 * bitRev7 t + 1) * k) % q
  let Z := 17 ^ bitRev7 (64 / k + t / (2 * k)) % q
  if (t / k) % 2 = 0 then P == Z else (P + Z) % q == 0

theorem rootsOk : rootOk 1 ∧ rootOk 2 ∧ rootOk 4 ∧ rootOk 8 ∧ rootOk 16 ∧ rootOk 32 ∧ rootOk 64 := by
  decide +kernel

/-- `γₜ^128 = −1`: `Y^256 = −1` in every `GF(q)[Y]/(Y² − γₜ)`. -/
theorem gammaPow128 : (List.range 128).all (fun t => (17 ^ ((2 * bitRev7 t + 1) * 128) + 1) % q == 0)
    = true := by
  decide +kernel

/-! ## From the facts to the field -/

private theorem natCast_pow_mul (a b k : Nat) : (((a ^ b : Nat) : F)) ^ k = ((a ^ (b * k) : Nat) : F) := by
  rw [← Semiring.natCast_pow, Nat.pow_mul]

private theorem eq_of_mod {a b : Nat} (h : a % q = b % q) : ((a : Nat) : F) = ((b : Nat) : F) :=
  GF.natCast_eq_natCast_iff.mpr h

private theorem eq_neg_of_mod {a b : Nat} (h : (a % q + b % q) % q = 0) :
    ((a : Nat) : F) = -((b : Nat) : F) := by
  have h0 : ((a + b : Nat) : F) = ((0 : Nat) : F) :=
    GF.natCast_eq_natCast_iff.mpr (by rw [Nat.add_mod]; simpa using h)
  rw [Semiring.natCast_add, Semiring.natCast_zero] at h0
  grind

/-- The layer condition `evalAt_layer` needs, for leaf `t` at the layer with
blocks of `4k`. -/
theorem ypow_root {k t : Nat} (hk : rootOk k = true) (ht : t < 128) (hj : 64 / k + t / (2 * k) < 128) :
    ypow (gammas.getD t 0) (2 * k)
      = (if (t / k) % 2 = 0 then (zetas.drop (64 / k)).getD (t / (2 * k)) 0
         else -((zetas.drop (64 / k)).getD (t / (2 * k)) 0), 0) := by
  rw [ypow_two_mul, gammas_getD ht, natCast_pow_mul, getD_drop, zetas_getD hj]
  have h := List.all_eq_true.mp hk t (List.mem_range.mpr ht)
  simp only at h
  split
  · rename_i he
    simp only [he, ite_true, beq_iff_eq] at h
    rw [eq_of_mod (by simpa [Nat.mod_mod] using h)]
  · rename_i he
    simp only [he, ite_false, beq_iff_eq] at h
    rw [eq_neg_of_mod h]

/-! ## The NTT, layer by layer -/

theorem ntt_eq (h : List F) : ntt zetas h =
    layer nttBlock 2 64 (zetas.drop 64) (layer nttBlock 4 32 (zetas.drop 32)
      (layer nttBlock 8 16 (zetas.drop 16) (layer nttBlock 16 8 (zetas.drop 8)
        (layer nttBlock 32 4 (zetas.drop 4) (layer nttBlock 64 2 (zetas.drop 2)
          (layer nttBlock 128 1 (zetas.drop 1) h)))))) := by
  simp only [ntt, layers, ← List.drop_one, List.drop_drop]

/-- One layer of the chain: block `t / k` of the layer's output (blocks of
`2k`) evaluates at `γₜ` as block `t / (2k)` of its input (blocks of `4k`). -/
theorem step {k t : Nat} (hk : rootOk k = true) (ht : t < 128) (_hk0 : 0 < k)
    (hm : 64 / k * (2 * (2 * k)) = 256) (hj : t / (2 * k) < 64 / k)
    (hj' : 64 / k + t / (2 * k) < 128) (u : List F) (hu : u.length = 256) :
    evalAt (gammas.getD t 0) (chunk (2 * k) (t / k) (layer nttBlock (2 * k) (64 / k) (zetas.drop (64 / k)) u))
      = evalAt (gammas.getD t 0) (chunk (2 * (2 * k)) (t / (2 * k)) u) := by
  have hsplit : t / k = 2 * (t / (2 * k)) + (t / k) % 2 := by
    rw [Nat.mul_comm 2 k, ← Nat.div_div_eq_div_mul]; omega
  rw [hsplit]
  exact evalAt_layer _ u (by rw [hu, hm]) hj (Nat.mod_lt _ (by omega))
    (ypow_root hk ht hj')

/-- Pair `t` of `NTT(h)` is `h` evaluated in `GF(q)[Y]/(Y² − γₜ)`. -/
theorem ntt_pair (h : List F) (hl : h.length = 256) {t : Nat} (ht : t < 128) :
    toPair (chunk 2 t (ntt zetas h)) = evalAt (gammas.getD t 0) h := by
  obtain ⟨r1, r2, r4, r8, r16, r32, r64⟩ := rootsOk
  have L : ∀ (len m : Nat) (r u : List F), u.length = 256 → m * (2 * len) = 256 →
      (layer nttBlock len m r u).length = 256 := fun len m r u hu hm => by
    rw [length_layer nttBlock_linear len m r u (by rw [hu, hm]), hu]
  have hc : (chunk 2 t (ntt zetas h)).length = 2 :=
    length_chunk (by rw [length_ntt _ _ hl]; omega)
  have hpair : toPair (chunk 2 t (ntt zetas h)) = evalAt (gammas.getD t 0) (chunk 2 t (ntt zetas h)) := by
    generalize chunk 2 t (ntt zetas h) = c at hc ⊢
    match c, hc with
    | [x, y], _ => rw [evalAt_pair]; rfl
  rw [hpair, ntt_eq]
  have l1 := L 128 1 (zetas.drop 1) h hl rfl
  have l2 := L 64 2 (zetas.drop 2) _ l1 rfl
  have l4 := L 32 4 (zetas.drop 4) _ l2 rfl
  have l8 := L 16 8 (zetas.drop 8) _ l4 rfl
  have l16 := L 8 16 (zetas.drop 16) _ l8 rfl
  have l32 := L 4 32 (zetas.drop 32) _ l16 rfl
  have s1 := step (k := 1) r1 ht (by decide) (by decide) (by omega) (by omega) _ l32
  have s2 := step (k := 2) r2 ht (by decide) (by decide) (by omega) (by omega) _ l16
  have s4 := step (k := 4) r4 ht (by decide) (by decide) (by omega) (by omega) _ l8
  have s8 := step (k := 8) r8 ht (by decide) (by decide) (by omega) (by omega) _ l4
  have s16 := step (k := 16) r16 ht (by decide) (by decide) (by omega) (by omega) _ l2
  have s32 := step (k := 32) r32 ht (by decide) (by decide) (by omega) (by omega) _ l1
  have s64 := step (k := 64) r64 ht (by decide) (by decide) (by omega) (by omega) _ hl
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.div_one] at s1 s2 s4 s8 s16 s32 s64
  rw [s1, s2, s4, s8, s16, s32, s64, show t / 128 = 0 by omega, chunk_zero,
    List.take_of_length_le (by omega)]

/-! ## The theorems -/

/-- The NTT turns multiplication in `R_q` into MultiplyNTTs (FIPS 203 §4.3.1). -/
theorem ntt_nmul (f g : List F) (hf : f.length = 256) (hg : g.length = 256) :
    ntt zetas (nmul f g) = baseMul gammas (ntt zetas f) (ntt zetas g) := by
  have hne : g ≠ [] := by intro h; rw [h] at hg; simp at hg
  have hn : (nmul f g).length = 256 := by rw [length_nmul f g hne, hg]
  apply eq_of_chunks 128 _ _ (by rw [length_ntt _ _ hn])
    (by rw [length_baseMul _ _ _ (by rw [length_gammas, length_ntt _ _ hf]; omega)
      (by rw [length_gammas, length_ntt _ _ hg]; omega), length_gammas])
  intro t ht
  have hy : ypow (gammas.getD t 0) 256 = (-1, 0) := by
    have h := List.all_eq_true.mp gammaPow128 t (List.mem_range.mpr ht)
    simp only [beq_iff_eq] at h
    rw [show 256 = 2 * 128 from rfl, ypow_two_mul, gammas_getD ht, natCast_pow_mul,
      eq_neg_of_mod (b := 1) (by simpa [Nat.add_mod] using h), Semiring.natCast_one]
  rw [ntt_pair _ hn ht, chunk_baseMul t gammas _ _ (by rw [length_gammas]; exact ht)
      (by rw [length_gammas, length_ntt _ _ hf]; omega) (by rw [length_gammas, length_ntt _ _ hg]; omega),
    ntt_pair _ hf ht, ntt_pair _ hg ht, evalAt_nmul hy f g hg hne]

theorem cancelOk : CancelRoots 256 [128, 64, 32, 16, 8, 4, 2] zetas.tail izetas.tail := by
  simp only [CancelRoots, counts, InvPairs, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, and_true]
  decide +kernel

/-- NTT⁻¹ inverts the NTT, for every polynomial. -/
theorem invNtt_ntt (f : List F) (hf : f.length = 256) : invNtt izetas ninv (ntt zetas f) = f := by
  simp only [invNtt, ntt]
  rw [show ([2, 4, 8, 16, 32, 64, 128] : List Nat) = [128, 64, 32, 16, 8, 4, 2].reverse from rfl,
    layers_cancel 256 _ _ _ _ fits_ntt hf cancelOk, vsmul_vsmul_mul,
    show ninv * (2 : F) ^ [128, 64, 32, 16, 8, 4, 2].length = 1 by decide, vsmul_one]

/-- The NTT inverts NTT⁻¹, for every list of 256 coefficients. -/
theorem ntt_invNtt (f : List F) (hf : f.length = 256) : ntt zetas (invNtt izetas ninv f) = f := by
  have hI := length_layers invNttBlock_linear 256 [2, 4, 8, 16, 32, 64, 128] izetas.tail f
    fits_invNtt hf
  simp only [invNtt]
  rw [ntt_smul _ _ _ hI]
  simp only [ntt]
  rw [show ([2, 4, 8, 16, 32, 64, 128] : List Nat) = [128, 64, 32, 16, 8, 4, 2].reverse from rfl,
    layers_cancel' 256 _ _ _ _ fits_ntt hf cancelOk, vsmul_vsmul_mul,
    show ninv * (2 : F) ^ [128, 64, 32, 16, 8, 4, 2].length = 1 by decide, vsmul_one]

end Spec.Ntt.MlKem
