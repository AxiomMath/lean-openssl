module

public import NttMlKem

@[expose] public section

/-!
# K-PKE decryption, as algebra over `GF(3329)`

FIPS 203's K-PKE (§5) in the NTT domain, with the key, the randomness and the
rounding errors as arbitrary vectors.
-/

namespace Spec.Ntt.MlKem

open Spec.Ntt

/-! ## Pointwise reasoning -/

theorem getD_vadd : ∀ (a b : List F) (i : Nat), i < a.length → i < b.length →
    (vadd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | x :: xs, y :: ys, 0, _, _ => by simp [vadd]
  | x :: xs, y :: ys, i + 1, ha, hb => by
    simp only [vadd, List.getD_cons_succ]
    exact getD_vadd xs ys i (by simpa using ha) (by simpa using hb)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)

theorem getD_vsmul (c : F) (a : List F) (i : Nat) (h : i < a.length) :
    (vsmul c a).getD i 0 = c * a.getD i 0 := by
  simp [vsmul, List.getD_eq_getElem?_getD, h]

theorem getD_vsub (a b : List F) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (vsub a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  rw [vsub_eq_vadd_neg, getD_vadd _ _ _ ha (by rw [length_vsmul]; exact hb), getD_vsmul _ _ _ hb]
  grind

theorem ext_getD {a b : List F} (h : a.length = b.length) (hi : ∀ i < a.length, a.getD i 0 = b.getD i 0) :
    a = b := by
  apply List.ext_getElem h
  intro i h1 h2
  have := hi i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

/-! ## Sums over indices -/

/-- The zero polynomial. -/
abbrev Z : List F := zeros 256

/-- The NTT and its inverse, with FIPS 203's roots. -/
abbrev NT (x : List F) : List F := ntt zetas x
abbrev NI (x : List F) : List F := invNtt izetas ninv x

/-- `Σᵢ<k f i`. -/
def sumR (k : Nat) (f : Nat → List F) : List F := (List.range k).foldl (fun acc i => vadd acc (f i)) Z

theorem sumR_succ (k : Nat) (f : Nat → List F) : sumR (k + 1) f = vadd (sumR k f) (f k) := by
  simp only [sumR, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_sumR (k : Nat) (f : Nat → List F) (hf : ∀ i < k, (f i).length = 256) :
    (sumR k f).length = 256 := by
  induction k with
  | zero => simp [sumR, Z, length_zeros]
  | succ k ih =>
    rw [sumR_succ, length_vadd, ih (fun i hi => hf i (by omega)), hf k (by omega)]; rfl

theorem sumR_congr {k : Nat} {f g : Nat → List F} (h : ∀ i < k, f i = g i) : sumR k f = sumR k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumR_succ, sumR_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumR_add (k : Nat) (f g : Nat → List F) (hf : ∀ i < k, (f i).length = 256)
    (hg : ∀ i < k, (g i).length = 256) :
    sumR k (fun i => vadd (f i) (g i)) = vadd (sumR k f) (sumR k g) := by
  induction k with
  | zero =>
    simp only [sumR, List.range_zero, List.foldl_nil]
    have h := vadd_zeros (R := F) Z
    rw [length_zeros] at h
    exact h.symm
  | succ k ih =>
    rw [sumR_succ, sumR_succ, sumR_succ, ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))]
    apply ext_getD
    · simp [length_vadd, length_sumR k f (fun i hi => hf i (by omega)),
        length_sumR k g (fun i hi => hg i (by omega)), hf k (by omega), hg k (by omega)]
    · intro i hi
      have l1 := length_sumR k f (fun i hi => hf i (by omega))
      have l2 := length_sumR k g (fun i hi => hg i (by omega))
      have l3 := hf k (by omega)
      have l4 := hg k (by omega)
      simp only [length_vadd, l1, l2, l3, l4, Nat.min_self] at hi
      rw [getD_vadd _ _ _ (by simp [length_vadd, l1, l2]; omega) (by simp [length_vadd, l3, l4]; omega),
        getD_vadd _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega),
        getD_vadd _ _ _ (by simp [length_vadd, l1, l3]; omega) (by simp [length_vadd, l2, l4]; omega),
        getD_vadd _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega)]
      grind

theorem length_gammas' : 2 * gammas.length = 256 := by rw [length_gammas]

theorem baseMul_zeros_left : ∀ (gs y : List F), 2 * gs.length ≤ y.length →
    baseMul gs (zeros (2 * gs.length)) y = zeros (2 * gs.length)
  | [], _, _ => rfl
  | g :: gs, y0 :: y1 :: ys, h => by
    have : 2 * (g :: gs).length = 2 * gs.length + 1 + 1 := by simp; omega
    rw [this]
    simp only [zeros, List.replicate_succ, baseMul, pmul] at *
    have ih := baseMul_zeros_left gs ys (by simp at h; omega)
    simp only [zeros] at ih
    rw [ih]; congr 1
    · grind
    · congr 1; grind
  | _ :: _, [], h => by simp at h
  | _ :: _, [_], h => by simp at h; omega

/-- MultiplyNTTs with `ntt/`'s `γ`s. -/
abbrev bm (a b : List F) : List F := baseMul gammas a b

theorem length_bm {a b : List F} (ha : a.length = 256) (hb : b.length = 256) : (bm a b).length = 256 := by
  rw [length_baseMul_eq gammas a b (by rw [ha, length_gammas]) (by rw [hb, length_gammas]), length_gammas]

theorem bm_sumR_left (k : Nat) (f : Nat → List F) (y : List F) (hf : ∀ i < k, (f i).length = 256)
    (hy : y.length = 256) : bm (sumR k f) y = sumR k (fun l => bm (f l) y) := by
  induction k with
  | zero =>
    simp only [sumR, List.range_zero, List.foldl_nil, bm, Z]
    rw [← length_gammas', baseMul_zeros_left _ _ (by rw [hy, length_gammas']; exact Nat.le_refl _)]
  | succ k ih =>
    rw [sumR_succ, sumR_succ, bm, baseMul_vadd_left _ _ _ _
      (by rw [length_sumR k f (fun i hi => hf i (by omega)), length_gammas']; exact Nat.le_refl _)
      (by rw [hf k (by omega), length_gammas']; exact Nat.le_refl _) (by rw [hy, length_gammas']; exact Nat.le_refl _),
      ← bm, ih (fun i hi => hf i (by omega))]

theorem bm_sumR_right (k : Nat) (f : Nat → List F) (y : List F) (hf : ∀ i < k, (f i).length = 256)
    (hy : y.length = 256) : bm y (sumR k f) = sumR k (fun l => bm y (f l)) := by
  rw [bm, baseMul_comm, ← bm, bm_sumR_left k f y hf hy]
  exact sumR_congr (fun i _ => by rw [bm, baseMul_comm])

theorem sumR_swap (k m : Nat) (g : Nat → Nat → List F) (hg : ∀ l < m, ∀ j < k, (g l j).length = 256) :
    sumR k (fun j => sumR m (fun l => g l j)) = sumR m (fun l => sumR k (fun j => g l j)) := by
  induction k with
  | zero =>
    simp only [sumR, List.range_zero, List.foldl_nil]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ← ih (fun l hl j hj => hg l (by omega) j hj)]
      simp only [List.foldl_cons, List.foldl_nil]
      have h := vadd_zeros (R := F) Z
      rw [length_zeros] at h
      exact h.symm
  | succ k ih =>
    rw [sumR_succ, ih (fun l hl j hj => hg l hl j (by omega)),
      ← sumR_add m _ _ (fun l hl => length_sumR k _ (fun j hj => hg l hl j (by omega)))
        (fun l hl => hg l hl k (by omega))]
    exact sumR_congr (fun l _ => (sumR_succ k _).symm)

/-! ## The decryption identity -/

/-- K-PKE decryption gives the message plus the noise, with `Mx l j = Â[j, l]`. -/
theorem kpke_decrypt_eq (k : Nat) (S E Y E1 DU : Nat → List F) (Mx : Nat → Nat → List F)
    (E2 DV Mu : List F)
    (hS : ∀ i < k, (S i).length = 256) (hE : ∀ i < k, (E i).length = 256)
    (hY : ∀ i < k, (Y i).length = 256) (hE1 : ∀ i < k, (E1 i).length = 256)
    (hDU : ∀ i < k, (DU i).length = 256) (hM : ∀ i < k, ∀ j < k, (Mx i j).length = 256)
    (hE2 : E2.length = 256) (hDV : DV.length = 256) (hMu : Mu.length = 256) :
    let Th := fun j => vadd (E j) (sumR k (fun l => bm (Mx l j) (S l)))
    let U := fun i => vadd (NI (sumR k (fun j => bm (Mx i j) (Y j)))) (E1 i)
    let V := vadd (vadd (NI (sumR k (fun j => bm (Th j) (Y j)))) E2) Mu
    vsub (vadd V DV) (NI (sumR k (fun i => bm (S i) (NT (vadd (U i) (DU i))))))
      = vadd Mu (vsub (vadd (vadd E2 DV) (NI (sumR k (fun j => bm (E j) (Y j)))))
          (NI (sumR k (fun i => bm (S i) (NT (vadd (E1 i) (DU i))))))) := by
  intro Th U V
  let X := fun i => sumR k (fun j => bm (Mx i j) (Y j))
  let B := fun i => NT (vadd (E1 i) (DU i))
  have hX : ∀ i < k, (X i).length = 256 := fun i hi =>
    length_sumR k _ (fun j hj => length_bm (hM i hi j hj) (hY j hj))
  have hED : ∀ i < k, (vadd (E1 i) (DU i)).length = 256 := fun i hi => by
    rw [length_vadd, hE1 i hi, hDU i hi]; rfl
  have hB : ∀ i < k, (B i).length = 256 := fun i hi => length_ntt _ _ (hED i hi)
  have h1 : ∀ i < k, NT (vadd (U i) (DU i)) = vadd (X i) (B i) := fun i hi => by
    show ntt zetas (vadd (vadd (NI (X i)) (E1 i)) (DU i)) = _
    rw [vadd_assoc, ntt_add _ _ _ (length_invNtt _ _ _ (hX i hi)) (hED i hi), ntt_invNtt _ (hX i hi)]
  have h2 : sumR k (fun i => bm (S i) (NT (vadd (U i) (DU i))))
      = vadd (sumR k (fun i => bm (S i) (X i))) (sumR k (fun i => bm (S i) (B i))) := by
    rw [← sumR_add k _ _ (fun i hi => length_bm (hS i hi) (hX i hi))
      (fun i hi => length_bm (hS i hi) (hB i hi))]
    exact sumR_congr (fun i hi => by
      rw [h1 i hi, bm, baseMul_vadd_right _ _ _ _
        (by rw [hX i hi, length_gammas']; exact Nat.le_refl _)
        (by rw [hB i hi, length_gammas']; exact Nat.le_refl _)
        (by rw [hS i hi, length_gammas']; exact Nat.le_refl _)])
  have hMS : ∀ j < k, (sumR k (fun l => bm (Mx l j) (S l))).length = 256 := fun j hj =>
    length_sumR k _ (fun l hl => length_bm (hM l hl j hj) (hS l hl))
  have h3 : sumR k (fun j => bm (Th j) (Y j))
      = vadd (sumR k (fun j => bm (E j) (Y j))) (sumR k (fun i => bm (S i) (X i))) := by
    have e1 : sumR k (fun j => bm (Th j) (Y j)) = vadd (sumR k (fun j => bm (E j) (Y j)))
        (sumR k (fun j => bm (sumR k (fun l => bm (Mx l j) (S l))) (Y j))) := by
      rw [← sumR_add k _ _ (fun j hj => length_bm (hE j hj) (hY j hj))
        (fun j hj => length_bm (hMS j hj) (hY j hj))]
      exact sumR_congr (fun j hj => by
        show bm (vadd (E j) _) (Y j) = _
        rw [bm, baseMul_vadd_left _ _ _ _ (by rw [hE j hj, length_gammas']; exact Nat.le_refl _)
          (by rw [hMS j hj, length_gammas']; exact Nat.le_refl _)
          (by rw [hY j hj, length_gammas']; exact Nat.le_refl _)])
    rw [e1]
    congr 1
    rw [sumR_congr (fun j hj => bm_sumR_left k _ (Y j) (fun l hl => length_bm (hM l hl j hj) (hS l hl))
      (hY j hj)), sumR_swap k k _ (fun l hl j hj => length_bm (length_bm (hM l hl j hj) (hS l hl)) (hY j hj))]
    exact sumR_congr (fun l hl => by
      show _ = bm (S l) (sumR k (fun j => bm (Mx l j) (Y j)))
      rw [bm_sumR_right k _ (S l) (fun j hj => length_bm (hM l hl j hj) (hY j hj)) (hS l hl)]
      exact sumR_congr (fun j hj => by
        simp only [bm]
        rw [baseMul_comm gammas (Mx l j) (S l), baseMul_assoc _ _ _ _
          (by rw [hS l hl, length_gammas']; exact Nat.le_refl _)
          (by rw [hM l hl j hj, length_gammas']; exact Nat.le_refl _)
          (by rw [hY j hj, length_gammas']; exact Nat.le_refl _)]))
  let P := sumR k (fun j => bm (E j) (Y j))
  let Q := sumR k (fun i => bm (S i) (X i))
  let R := sumR k (fun i => bm (S i) (B i))
  have hP : P.length = 256 := length_sumR k _ (fun j hj => length_bm (hE j hj) (hY j hj))
  have hQ : Q.length = 256 := length_sumR k _ (fun i hi => length_bm (hS i hi) (hX i hi))
  have hR : R.length = 256 := length_sumR k _ (fun i hi => length_bm (hS i hi) (hB i hi))
  show vsub (vadd (vadd (vadd (NI (sumR k (fun j => bm (Th j) (Y j)))) E2) Mu) DV)
      (NI (sumR k (fun i => bm (S i) (NT (vadd (U i) (DU i)))))) = _
  rw [h2, h3]
  show vsub (vadd (vadd (vadd (NI (vadd P Q)) E2) Mu) DV) (NI (vadd Q R))
    = vadd Mu (vsub (vadd (vadd E2 DV) (NI P)) (NI R))
  simp only [NI]
  rw [invNtt_add _ _ _ _ hP hQ, invNtt_add _ _ _ _ hQ hR]
  have lP := length_invNtt izetas P ninv hP
  have lQ := length_invNtt izetas Q ninv hQ
  have lR := length_invNtt izetas R ninv hR
  apply ext_getD
  · simp [length_vadd, length_vsub, lP, lQ, lR, hE2, hDV, hMu]
  · intro i hi
    simp only [length_vsub, length_vadd, lP, lQ, lR, hE2, hDV, hMu, Nat.min_self] at hi
    have l2 : (vadd (invNtt izetas ninv P) (invNtt izetas ninv Q)).length = 256 := by
      simp [length_vadd, lP, lQ]
    have l3 : (vadd (vadd (invNtt izetas ninv P) (invNtt izetas ninv Q)) E2).length = 256 := by
      simp [length_vadd, l2, hE2]
    have l4 : (vadd (vadd (vadd (invNtt izetas ninv P) (invNtt izetas ninv Q)) E2) Mu).length = 256 := by
      simp [length_vadd, l3, hMu]
    have l5 : (vadd (vadd (vadd (vadd (invNtt izetas ninv P) (invNtt izetas ninv Q)) E2) Mu) DV).length
        = 256 := by simp [length_vadd, l4, hDV]
    have l6 : (vadd (invNtt izetas ninv Q) (invNtt izetas ninv R)).length = 256 := by
      simp [length_vadd, lQ, lR]
    have l7 : (vadd E2 DV).length = 256 := by simp [length_vadd, hE2, hDV]
    have l8 : (vadd (vadd E2 DV) (invNtt izetas ninv P)).length = 256 := by simp [length_vadd, l7, lP]
    have l9 : (vsub (vadd (vadd E2 DV) (invNtt izetas ninv P)) (invNtt izetas ninv R)).length = 256 := by
      simp [length_vsub, l8, lR]
    rw [getD_vsub _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega),
      getD_vadd _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega),
      getD_vadd _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega),
      getD_vadd _ _ _ (by omega) (by omega), getD_vsub _ _ _ (by omega) (by omega),
      getD_vadd _ _ _ (by omega) (by omega), getD_vadd _ _ _ (by omega) (by omega)]
    grind

end Spec.Ntt.MlKem
