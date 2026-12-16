module

public import PrimeField

@[expose] public section

/-!
# The number-theoretic transform, over any commutative ring

FIPS 203 §4.3's NTT and its inverse as layers of butterflies, with vectors as lists.
-/

namespace Spec.Ntt

open Lean.Grind

variable {R : Type} [CommRing R]

/-! ## Vectors -/

/-- Componentwise sum (the shorter length). -/
def vadd : List R → List R → List R
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | _, _ => []

/-- Componentwise difference. -/
def vsub : List R → List R → List R
  | a :: as, b :: bs => (a - b) :: vsub as bs
  | _, _ => []

/-- A scalar times a vector. -/
def vsmul (c : R) (v : List R) : List R := v.map (c * ·)

theorem length_vadd : ∀ (a b : List R), (vadd a b).length = min a.length b.length
  | _ :: _, _ :: _ => by simp [vadd, length_vadd, Nat.succ_min_succ]
  | [], _ => by simp [vadd]
  | _ :: _, [] => by simp [vadd]

theorem length_vsub : ∀ (a b : List R), (vsub a b).length = min a.length b.length
  | _ :: _, _ :: _ => by simp [vsub, length_vsub, Nat.succ_min_succ]
  | [], _ => by simp [vsub]
  | _ :: _, [] => by simp [vsub]

theorem length_vsmul (c : R) (v : List R) : (vsmul c v).length = v.length := by
  simp [vsmul]

theorem take_vadd : ∀ (n : Nat) (a b : List R), (vadd a b).take n = vadd (a.take n) (b.take n)
  | 0, _, _ => by simp [vadd]
  | _ + 1, [], _ => by simp [vadd]
  | _ + 1, _ :: _, [] => by simp [vadd]
  | n + 1, _ :: _, _ :: _ => by simp [vadd, take_vadd n]

theorem drop_vadd : ∀ (n : Nat) (a b : List R), (vadd a b).drop n = vadd (a.drop n) (b.drop n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp [vadd]
  | _ + 1, _ :: _, [] => by simp [vadd]
  | n + 1, _ :: _, _ :: _ => by simp [vadd, drop_vadd n]

theorem take_vsmul (n : Nat) (c : R) (v : List R) : (vsmul c v).take n = vsmul c (v.take n) := by
  simp [vsmul, List.map_take]

theorem drop_vsmul (n : Nat) (c : R) (v : List R) : (vsmul c v).drop n = vsmul c (v.drop n) := by
  simp [vsmul, List.map_drop]

theorem vadd_append {a b c d : List R} (h : a.length = c.length) :
    vadd (a ++ b) (c ++ d) = vadd a c ++ vadd b d := by
  induction a generalizing c with
  | nil => cases c <;> simp_all [vadd]
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys => simp only [List.cons_append, vadd, ih (by simpa using h)]

theorem vsmul_append (c : R) (a b : List R) : vsmul c (a ++ b) = vsmul c a ++ vsmul c b := by
  simp [vsmul]

/-- The four ring identities the butterflies need, on whole vectors. -/
theorem vadd_vadd_smul_vadd (z : R) :
    ∀ (a b c d : List R), a.length = b.length → c.length = d.length →
      vadd (vadd a b) (vsmul z (vadd c d)) = vadd (vadd a (vsmul z c)) (vadd b (vsmul z d))
  | x :: xs, y :: ys, u :: us, w :: ws, h1, h2 => by
    simp only [vadd, vsmul, List.map_cons] at *
    have := vadd_vadd_smul_vadd z xs ys us ws (by simpa using h1) (by simpa using h2)
    simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], [], _, _, _, _ => by simp [vadd]
  | _ :: _, _ :: _, [], [], _, _ => by simp [vadd, vsmul]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

theorem vsub_vadd_smul_vadd (z : R) :
    ∀ (a b c d : List R), a.length = b.length → c.length = d.length →
      vsub (vadd a b) (vsmul z (vadd c d)) = vadd (vsub a (vsmul z c)) (vsub b (vsmul z d))
  | x :: xs, y :: ys, u :: us, w :: ws, h1, h2 => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := vsub_vadd_smul_vadd z xs ys us ws (by simpa using h1) (by simpa using h2)
    simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], [], _, _, _, _ => by simp [vadd, vsub]
  | _ :: _, _ :: _, [], [], _, _ => by simp [vadd, vsub, vsmul]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

theorem vadd_vadd_vadd :
    ∀ (a b c d : List R), a.length = b.length → c.length = d.length →
      vadd (vadd a b) (vadd c d) = vadd (vadd a c) (vadd b d)
  | x :: xs, y :: ys, u :: us, w :: ws, h1, h2 => by
    simp only [vadd] at *
    rw [vadd_vadd_vadd xs ys us ws (by simpa using h1) (by simpa using h2)]; congr 1; grind
  | [], [], _, _, _, _ => by simp [vadd]
  | _ :: _, _ :: _, [], [], _, _ => by simp [vadd]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

theorem smul_vsub_vadd (z : R) :
    ∀ (a b c d : List R), a.length = b.length → c.length = d.length →
      vsmul z (vsub (vadd a b) (vadd c d)) = vadd (vsmul z (vsub a c)) (vsmul z (vsub b d))
  | x :: xs, y :: ys, u :: us, w :: ws, h1, h2 => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := smul_vsub_vadd z xs ys us ws (by simpa using h1) (by simpa using h2)
    simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], [], _, _, _, _ => by simp [vadd, vsub, vsmul]
  | _ :: _, _ :: _, [], [], _, _ => by simp [vadd, vsub, vsmul]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h

theorem vsmul_vadd (c : R) : ∀ (a b : List R), vsmul c (vadd a b) = vadd (vsmul c a) (vsmul c b)
  | x :: xs, y :: ys => by
    simp only [vadd, vsmul, List.map_cons] at *
    have := vsmul_vadd c xs ys; simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], _ => by simp [vadd, vsmul]
  | _ :: _, [] => by simp [vadd, vsmul]

theorem vsmul_vsub (c : R) : ∀ (a b : List R), vsmul c (vsub a b) = vsub (vsmul c a) (vsmul c b)
  | x :: xs, y :: ys => by
    simp only [vsub, vsmul, List.map_cons] at *
    have := vsmul_vsub c xs ys; simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], _ => by simp [vsub, vsmul]
  | _ :: _, [] => by simp [vsub, vsmul]

theorem vsmul_vsmul (c z : R) (v : List R) : vsmul z (vsmul c v) = vsmul c (vsmul z v) := by
  simp only [vsmul, List.map_map]; congr 1; funext x; simp only [Function.comp]; grind

/-! ## The butterflies -/

/-- One block of a forward layer (Algorithm 9 lines 5-10). -/
def nttBlock (z : R) (len : Nat) (blk : List R) : List R :=
  let a := blk.take len
  let t := vsmul z (blk.drop len)
  vadd a t ++ vsub a t

/-- One block of an inverse layer (Algorithm 10 lines 5-10), with `ζ' = −ζ`: `ζ'·(a − b)` is
`ζ·(b − a)`. -/
def invNttBlock (z : R) (len : Nat) (blk : List R) : List R :=
  let a := blk.take len
  let b := blk.drop len
  vadd a b ++ vsmul z (vsub a b)

/-- A layer: `m` consecutive blocks of `2·len`, block `j` with the `j`-th of
`roots`. -/
def layer (blk : R → Nat → List R → List R) (len : Nat) : Nat → List R → List R → List R
  | 0, _, _ => []
  | m + 1, roots, f =>
    blk (roots.headD 0) len (f.take (2 * len)) ++ layer blk len m roots.tail (f.drop (2 * len))

/-- The layers `lens` in order over `N` coefficients, each taking the next
`N / (2·len)` roots. -/
def layers (blk : R → Nat → List R → List R) (N : Nat) : List Nat → List R → List R → List R
  | [], _, f => f
  | len :: lens, roots, f =>
    layers blk N lens (roots.drop (N / (2 * len))) (layer blk len (N / (2 * len)) roots f)

/-- Algorithm 9, NTT, on 256 coefficients: `len = 128, 64, …, 2`, the roots
`roots[1..127]` in order. -/
def ntt (roots : List R) (f : List R) : List R :=
  layers nttBlock 256 [128, 64, 32, 16, 8, 4, 2] roots.tail f

/-- Algorithm 10, NTT⁻¹: `len = 2, 4, …, 128`, the roots `iroots[1..127]` in
order, then multiplication by `scale` (`128⁻¹`). -/
def invNtt (iroots : List R) (scale : R) (f : List R) : List R :=
  vsmul scale (layers invNttBlock 256 [2, 4, 8, 16, 32, 64, 128] iroots.tail f)

/-! ## Linearity -/

/-- What a block function needs for its layers to be linear: it keeps the
length `2·len` and commutes with sums and scalar multiples. -/
structure LinearBlock (blk : R → Nat → List R → List R) : Prop where
  length : ∀ z len x, x.length = 2 * len → (blk z len x).length = 2 * len
  add : ∀ z len x y, x.length = 2 * len → y.length = 2 * len →
    blk z len (vadd x y) = vadd (blk z len x) (blk z len y)
  smul : ∀ z len c x, x.length = 2 * len → blk z len (vsmul c x) = vsmul c (blk z len x)

theorem nttBlock_linear : LinearBlock (R := R) nttBlock where
  length z len x hx := by
    simp only [nttBlock, List.length_append, length_vadd, length_vsub, length_vsmul,
      List.length_take, List.length_drop, hx]; try omega
  add z len x y hx hy := by
    simp only [nttBlock, take_vadd, drop_vadd]
    have ha : (x.take len).length = (y.take len).length := by simp [hx, hy]
    have hb : (x.drop len).length = (y.drop len).length := by simp [hx, hy]
    rw [vadd_vadd_smul_vadd z _ _ _ _ ha hb, vsub_vadd_smul_vadd z _ _ _ _ ha hb,
      vadd_append (by simp [length_vadd, length_vsmul, hx, hy])]
  smul z len c x hx := by
    simp only [nttBlock, take_vsmul, drop_vsmul, vsmul_append, vsmul_vadd, vsmul_vsub, vsmul_vsmul]

theorem invNttBlock_linear : LinearBlock (R := R) invNttBlock where
  length z len x hx := by
    simp only [invNttBlock, List.length_append, length_vadd, length_vsub, length_vsmul,
      List.length_take, List.length_drop, hx]; try omega
  add z len x y hx hy := by
    simp only [invNttBlock, take_vadd, drop_vadd]
    have ha : (x.take len).length = (y.take len).length := by simp [hx, hy]
    have hb : (x.drop len).length = (y.drop len).length := by simp [hx, hy]
    rw [vadd_vadd_vadd _ _ _ _ ha hb, smul_vsub_vadd z _ _ _ _ ha hb,
      vadd_append (by simp [length_vadd, hx, hy])]
  smul z len c x hx := by
    simp only [invNttBlock, take_vsmul, drop_vsmul, vsmul_append, vsmul_vadd, vsmul_vsub,
      vsmul_vsmul]

variable {blk : R → Nat → List R → List R}

omit [CommRing R] in
private theorem length_take_block {f : List R} {m k : Nat} (h : f.length = (m + 1) * k) :
    (f.take k).length = k := by
  rw [List.length_take, h, Nat.succ_mul]; omega

omit [CommRing R] in
private theorem length_drop_block {f : List R} {m k : Nat} (h : f.length = (m + 1) * k) :
    (f.drop k).length = m * k := by
  rw [List.length_drop, h, Nat.succ_mul]; omega

theorem length_layer (hb : LinearBlock blk) (len : Nat) :
    ∀ m roots (f : List R), f.length = m * (2 * len) → (layer blk len m roots f).length = f.length
  | 0, _, f, h => by simp only [layer, List.length_nil]; rw [h, Nat.zero_mul]
  | m + 1, roots, f, h => by
    simp only [layer, List.length_append]
    rw [hb.length _ _ _ (length_take_block h),
      length_layer hb len m _ _ (length_drop_block h), List.length_drop, h,
      Nat.succ_mul m (2 * len)]; omega

theorem layer_add (hb : LinearBlock blk) (len : Nat) :
    ∀ m roots (f g : List R), f.length = m * (2 * len) → g.length = m * (2 * len) →
      layer blk len m roots (vadd f g) = vadd (layer blk len m roots f) (layer blk len m roots g)
  | 0, _, _, _, _, _ => by simp [layer, vadd]
  | m + 1, roots, f, g, hf, hg => by
    simp only [layer, take_vadd, drop_vadd]
    have h1 := length_take_block hf
    have h2 := length_take_block hg
    rw [hb.add _ _ _ _ h1 h2, layer_add hb len m _ _ _ (length_drop_block hf) (length_drop_block hg),
      vadd_append (by rw [hb.length _ _ _ h1, hb.length _ _ _ h2])]

theorem layer_smul (hb : LinearBlock blk) (len : Nat) (c : R) :
    ∀ m roots (f : List R), f.length = m * (2 * len) →
      layer blk len m roots (vsmul c f) = vsmul c (layer blk len m roots f)
  | 0, _, _, _ => by simp [layer, vsmul]
  | m + 1, roots, f, hf => by
    simp only [layer, take_vsmul, drop_vsmul, vsmul_append]
    rw [hb.smul _ _ _ _ (length_take_block hf), layer_smul hb len c m _ _ (length_drop_block hf)]

/-- The lengths a layer list works on: every `len` divides `N` in blocks of
`2·len`. -/
def Fits (N : Nat) (lens : List Nat) : Prop := ∀ len ∈ lens, N / (2 * len) * (2 * len) = N

theorem length_layers (hb : LinearBlock blk) (N : Nat) :
    ∀ lens roots (f : List R), Fits N lens → f.length = N → (layers blk N lens roots f).length = N
  | [], _, f, _, h => by simpa [layers] using h
  | len :: lens, roots, f, hfit, h => by
    simp only [layers]
    have hl := hfit len (by simp)
    apply length_layers hb N lens _ _ (fun l hl' => hfit l (by simp [hl'])) 
    rw [length_layer hb len _ _ _ (by rw [h, hl]), h]

theorem layers_add (hb : LinearBlock blk) (N : Nat) :
    ∀ lens roots (f g : List R), Fits N lens → f.length = N → g.length = N →
      layers blk N lens roots (vadd f g) = vadd (layers blk N lens roots f) (layers blk N lens roots g)
  | [], _, _, _, _, _, _ => by simp [layers]
  | len :: lens, roots, f, g, hfit, hf, hg => by
    simp only [layers]
    have hl := hfit len (by simp)
    have hfit' : Fits N lens := fun l hl' => hfit l (by simp [hl'])
    rw [layer_add hb len _ _ _ _ (by rw [hf, hl]) (by rw [hg, hl])]
    exact layers_add hb N lens _ _ _ hfit' (by rw [length_layer hb len _ _ _ (by rw [hf, hl]), hf])
      (by rw [length_layer hb len _ _ _ (by rw [hg, hl]), hg])

theorem layers_smul (hb : LinearBlock blk) (N : Nat) (c : R) :
    ∀ lens roots (f : List R), Fits N lens → f.length = N →
      layers blk N lens roots (vsmul c f) = vsmul c (layers blk N lens roots f)
  | [], _, _, _, _ => by simp [layers]
  | len :: lens, roots, f, hfit, hf => by
    simp only [layers]
    have hl := hfit len (by simp)
    have hfit' : Fits N lens := fun l hl' => hfit l (by simp [hl'])
    rw [layer_smul hb len c _ _ _ (by rw [hf, hl])]
    exact layers_smul hb N c lens _ _ hfit' (by rw [length_layer hb len _ _ _ (by rw [hf, hl]), hf])

theorem fits_ntt : Fits 256 [128, 64, 32, 16, 8, 4, 2] := by unfold Fits; decide
theorem fits_invNtt : Fits 256 [2, 4, 8, 16, 32, 64, 128] := by unfold Fits; decide

theorem length_ntt (roots f : List R) (h : f.length = 256) : (ntt roots f).length = 256 :=
  length_layers nttBlock_linear 256 _ _ _ fits_ntt h

theorem ntt_add (roots f g : List R) (hf : f.length = 256) (hg : g.length = 256) :
    ntt roots (vadd f g) = vadd (ntt roots f) (ntt roots g) :=
  layers_add nttBlock_linear 256 _ _ _ _ fits_ntt hf hg

theorem ntt_smul (roots f : List R) (c : R) (hf : f.length = 256) :
    ntt roots (vsmul c f) = vsmul c (ntt roots f) :=
  layers_smul nttBlock_linear 256 c _ _ _ fits_ntt hf

theorem length_invNtt (iroots f : List R) (s : R) (h : f.length = 256) :
    (invNtt iroots s f).length = 256 := by
  simp only [invNtt, length_vsmul]
  exact length_layers invNttBlock_linear 256 _ _ _ fits_invNtt h

theorem invNtt_add (iroots f g : List R) (s : R) (hf : f.length = 256) (hg : g.length = 256) :
    invNtt iroots s (vadd f g) = vadd (invNtt iroots s f) (invNtt iroots s g) := by
  simp only [invNtt]
  rw [layers_add invNttBlock_linear 256 _ _ _ _ fits_invNtt hf hg, vsmul_vadd]

theorem invNtt_smul (iroots f : List R) (s c : R) (hf : f.length = 256) :
    invNtt iroots s (vsmul c f) = vsmul c (invNtt iroots s f) := by
  simp only [invNtt]
  rw [layers_smul invNttBlock_linear 256 c _ _ _ fits_invNtt hf, vsmul_vsmul]

/-! ## The inverse layer undoes the forward layer -/

theorem headD_eq_getD (r : List R) : r.headD 0 = r.getD 0 0 := by cases r <;> rfl

theorem tail_getD (r : List R) (j : Nat) : r.tail.getD j 0 = r.getD (j + 1) 0 := by
  cases r <;> simp

omit [CommRing R] in
theorem take_append_of_length {a b : List R} {n : Nat} (h : a.length = n) : (a ++ b).take n = a := by
  subst h; simp

omit [CommRing R] in
theorem drop_append_of_length {a b : List R} {n : Nat} (h : a.length = n) : (a ++ b).drop n = b := by
  subst h; simp

theorem vadd_vadd_vsub {z : R} :
    ∀ (a b : List R), a.length = b.length →
      vadd (vadd a (vsmul z b)) (vsub a (vsmul z b)) = vsmul 2 a
  | x :: xs, y :: ys, h => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := vadd_vadd_vsub (z := z) xs ys (by simpa using h)
    simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], [], _ => by simp [vadd, vsmul]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem smul_vsub_vadd_vsub {z z' : R} (hz : z' * z = 1) :
    ∀ (a b : List R), a.length = b.length →
      vsmul z' (vsub (vadd a (vsmul z b)) (vsub a (vsmul z b))) = vsmul 2 b
  | x :: xs, y :: ys, h => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := smul_vsub_vadd_vsub hz xs ys (by simpa using h)
    simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], [], _ => by simp [vadd, vsub, vsmul]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem invNttBlock_nttBlock {z z' : R} (hz : z' * z = 1) (len : Nat) (blk : List R)
    (h : blk.length = 2 * len) : invNttBlock z' len (nttBlock z len blk) = vsmul 2 blk := by
  have ha : (blk.take len).length = len := by simp [h]; omega
  have hb : (blk.drop len).length = len := by simp [h]; omega
  have hl : (vadd (blk.take len) (vsmul z (blk.drop len))).length = len := by
    simp [length_vadd, length_vsmul, ha, hb]
  simp only [invNttBlock, nttBlock, take_append_of_length hl, drop_append_of_length hl]
  rw [vadd_vadd_vsub _ _ (by rw [ha, hb]), smul_vsub_vadd_vsub hz _ _ (by rw [ha, hb]),
    ← vsmul_append, List.take_append_drop]

/-- The first `m` roots of `ir` are inverse to those of `r`. -/
def InvPairs (m : Nat) (ir r : List R) : Prop := ∀ j, j < m → ir.getD j 0 * r.getD j 0 = 1

theorem layer_cancel (len : Nat) :
    ∀ m (ir r f : List R), InvPairs m ir r → f.length = m * (2 * len) →
      layer invNttBlock len m ir (layer nttBlock len m r f) = vsmul 2 f
  | 0, _, _, f, _, h => by
    simp only [layer]
    have : f = [] := List.eq_nil_of_length_eq_zero (by rw [h, Nat.zero_mul])
    subst this; rfl
  | m + 1, ir, r, f, hp0, h => by
    have hz : ir.headD 0 * r.headD 0 = 1 := by
      rw [headD_eq_getD, headD_eq_getD]; exact hp0 0 (by omega)
    have hp : InvPairs m ir.tail r.tail := fun j hj => by
      rw [tail_getD, tail_getD]; exact hp0 (j + 1) (by omega)
    have h1 : (f.take (2 * len)).length = 2 * len := length_take_block h
    have hb := nttBlock_linear.length (r.headD 0) len _ h1
    simp only [layer, take_append_of_length hb, drop_append_of_length hb]
    rw [invNttBlock_nttBlock hz len _ h1, layer_cancel len m _ _ _ hp (length_drop_block h),
      ← vsmul_append, List.take_append_drop]

/-! ## Evaluation in `R[Y]/(Y² − γ)`

An element `x + y·Y` of `R[Y]/(Y² − γ)` is the pair `(x, y)`. -/

/-- Multiplication in `R[Y]/(Y² − γ)` (FIPS 203 Algorithm 12, BaseCaseMultiply). -/
def pmul (γ : R) (x y : R × R) : R × R := (x.1 * y.1 + x.2 * y.2 * γ, x.1 * y.2 + x.2 * y.1)

def padd (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)

def psmul (c : R) (x : R × R) : R × R := (c * x.1, c * x.2)

/-- `Y` itself. -/
def pY : R × R := (0, 1)

/-- `f(Y)` in `R[Y]/(Y² − γ)`, by Horner's rule. -/
def evalAt (γ : R) : List R → R × R
  | [] => (0, 0)
  | c :: cs => padd (c, 0) (pmul γ pY (evalAt γ cs))

/-- `Yⁿ`. -/
def ypow (γ : R) : Nat → R × R
  | 0 => (1, 0)
  | n + 1 => pmul γ pY (ypow γ n)

theorem evalAt_vadd (γ : R) : ∀ (a b : List R), a.length = b.length →
    evalAt γ (vadd a b) = padd (evalAt γ a) (evalAt γ b)
  | x :: xs, y :: ys, h => by
    simp only [vadd, evalAt, evalAt_vadd γ xs ys (by simpa using h), padd, pmul, pY]
    congr 1 <;> grind
  | [], [], _ => by simp only [vadd, evalAt, padd]; congr 1 <;> grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem evalAt_vsub (γ : R) : ∀ (a b : List R), a.length = b.length →
    evalAt γ (vsub a b) = padd (evalAt γ a) (psmul (-1) (evalAt γ b))
  | x :: xs, y :: ys, h => by
    simp only [vsub, evalAt, evalAt_vsub γ xs ys (by simpa using h), padd, psmul, pmul, pY]
    congr 1 <;> grind
  | [], [], _ => by simp only [vsub, evalAt, padd, psmul]; congr 1 <;> grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem evalAt_vsmul (γ c : R) : ∀ (a : List R),
    evalAt γ (vsmul c a) = psmul c (evalAt γ a)
  | x :: xs => by
    have := evalAt_vsmul γ c xs
    simp only [vsmul] at this
    simp only [vsmul, List.map_cons, evalAt, this, padd, psmul, pmul, pY]
    congr 1 <;> grind
  | [] => by simp only [vsmul, List.map_nil, evalAt, psmul]; congr 1 <;> grind

theorem evalAt_append (γ : R) : ∀ (a b : List R),
    evalAt γ (a ++ b) = padd (evalAt γ a) (pmul γ (ypow γ a.length) (evalAt γ b))
  | [], b => by
    simp only [List.nil_append, evalAt, List.length_nil, ypow, padd, pmul]
    apply Prod.ext <;> simp <;> grind
  | x :: xs, b => by
    simp only [List.cons_append, evalAt, evalAt_append γ xs b, List.length_cons, ypow, padd,
      pmul, pY]
    congr 1 <;> grind

/-- A butterfly is evaluation: with `Y^len = ±z`, each half of the output evaluates like the
whole block. -/
theorem evalAt_block_fst {γ z : R} {len : Nat} (hy : ypow γ len = (z, 0)) (a b : List R)
    (ha : a.length = len) (hb : b.length = len) :
    evalAt γ (vadd a (vsmul z b)) = evalAt γ (a ++ b) := by
  rw [evalAt_vadd γ _ _ (by rw [length_vsmul, ha, hb]), evalAt_vsmul, evalAt_append, ha, hy]
  simp only [padd, psmul, pmul]; congr 1 <;> grind

theorem evalAt_block_snd {γ z : R} {len : Nat} (hy : ypow γ len = (-z, 0)) (a b : List R)
    (ha : a.length = len) (hb : b.length = len) :
    evalAt γ (vsub a (vsmul z b)) = evalAt γ (a ++ b) := by
  rw [evalAt_vsub γ _ _ (by rw [length_vsmul, ha, hb]), evalAt_vsmul, evalAt_append, ha, hy]
  simp only [padd, psmul, pmul]; congr 1 <;> grind

/-! ## Blocks of a list -/

/-- Block `j` of size `k`. -/
def chunk (k j : Nat) (u : List R) : List R := (u.drop (k * j)).take k

omit [CommRing R] in
theorem chunk_succ (k j : Nat) (u : List R) : chunk k (j + 1) u = chunk k j (u.drop k) := by
  simp only [chunk, List.drop_drop, Nat.mul_succ, Nat.add_comm]

omit [CommRing R] in
theorem chunk_zero (k : Nat) (u : List R) : chunk k 0 u = u.take k := by simp [chunk]

omit [CommRing R] in
theorem length_chunk {k j : Nat} {u : List R} (h : k * (j + 1) ≤ u.length) :
    (chunk k j u).length = k := by
  simp only [chunk, List.length_take, List.length_drop]; rw [Nat.mul_succ] at h; omega

omit [CommRing R] in
/-- Half `e` of block `j` of size `2·len` is block `2j + e` of size `len`. -/
theorem chunk_chunk (len j e : Nat) (he : e < 2) (u : List R) :
    chunk len e (chunk (2 * len) j u) = chunk len (2 * j + e) u := by
  simp only [chunk, List.drop_take, List.take_take, List.drop_drop]
  have h1 : 2 * len * j + len * e = len * (2 * j + e) := by
    rw [Nat.mul_add, Nat.mul_comm 2 len, Nat.mul_assoc]
  have h2 : min len (2 * len - len * e) = len := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp <;> omega
  rw [h1, h2]

/-- Block `j` of a layer's output is the butterfly of block `j` of its input. -/
theorem chunk_layer (hb : LinearBlock blk) (len : Nat) :
    ∀ j m (roots f : List R), j < m → f.length = m * (2 * len) →
      chunk (2 * len) j (layer blk len m roots f) = blk (roots.getD j 0) len (chunk (2 * len) j f)
  | _, 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, m + 1, roots, f, _, hf => by
    have hl := hb.length (roots.headD 0) len _ (length_take_block hf)
    rw [headD_eq_getD] at hl
    simp only [layer, chunk_zero, headD_eq_getD]
    exact take_append_of_length hl
  | j + 1, m + 1, roots, f, hj, hf => by
    have hl := hb.length (roots.headD 0) len _ (length_take_block hf)
    simp only [layer, chunk_succ, drop_append_of_length hl]
    rw [chunk_layer hb len j m _ _ (by omega) (length_drop_block hf), tail_getD]

theorem nttBlock_fst (z : R) (len : Nat) (u : List R) (h : u.length = 2 * len) :
    chunk len 0 (nttBlock z len u) = vadd (u.take len) (vsmul z (u.drop len)) := by
  have hl : (vadd (u.take len) (vsmul z (u.drop len))).length = len := by
    simp [length_vadd, length_vsmul, h]; omega
  simp only [chunk_zero, nttBlock, take_append_of_length hl]

theorem nttBlock_snd (z : R) (len : Nat) (u : List R) (h : u.length = 2 * len) :
    chunk len 1 (nttBlock z len u) = vsub (u.take len) (vsmul z (u.drop len)) := by
  have hl : (vadd (u.take len) (vsmul z (u.drop len))).length = len := by
    simp [length_vadd, length_vsmul, h]; omega
  have hl' : (vsub (u.take len) (vsmul z (u.drop len))).length = len := by
    simp [length_vsub, length_vsmul, h]; omega
  simp only [chunk, Nat.mul_one, nttBlock, drop_append_of_length hl]
  exact List.take_of_length_le (by omega)

/-- One forward layer, read as evaluation: half `e` of output block `j` evaluates at `γ` like
input block `j`. -/
theorem evalAt_layer {γ : R} {len m j e : Nat} (roots f : List R) (hf : f.length = m * (2 * len))
    (hj : j < m) (he : e < 2)
    (hy : ypow γ len = (if e = 0 then roots.getD j 0 else -(roots.getD j 0), 0)) :
    evalAt γ (chunk len (2 * j + e) (layer nttBlock len m roots f))
      = evalAt γ (chunk (2 * len) j f) := by
  have hc : (chunk (2 * len) j f).length = 2 * len := by
    apply length_chunk
    have := Nat.mul_le_mul_left (2 * len) (show j + 1 ≤ m from hj)
    rw [hf, Nat.mul_comm m]; exact this
  rw [← chunk_chunk len j e he, chunk_layer nttBlock_linear len j m _ _ hj hf]
  have ha : ((chunk (2 * len) j f).take len).length = len := by simp [hc]; omega
  have hb' : ((chunk (2 * len) j f).drop len).length = len := by simp [hc]; omega
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [nttBlock_fst _ _ _ hc, evalAt_block_fst (by simpa using hy) _ _ ha hb',
      List.take_append_drop]
  · rw [nttBlock_snd _ _ _ hc, evalAt_block_snd (by simpa using hy) _ _ ha hb',
      List.take_append_drop]

/-! ## Multiplication in `R[X]/(X^N + 1)` -/

/-- Multiplication by `X` in `R[X]/(X^N + 1)`, where `X^N = −1`. -/
def mulX (g : List R) : List R := -(g.getLastD 0) :: g.dropLast

/-- Schoolbook multiplication in `R[X]/(X^N + 1)`, with `N = g.length`. -/
def nmul : List R → List R → List R
  | [], g => vsmul 0 g
  | c :: cs, g => vadd (vsmul c g) (nmul cs (mulX g))

theorem length_mulX {g : List R} (h : g ≠ []) : (mulX g).length = g.length := by
  simp only [mulX, List.length_cons, List.length_dropLast]
  have : 0 < g.length := List.length_pos_iff.mpr h
  omega

theorem length_nmul : ∀ (cs g : List R), g ≠ [] → (nmul cs g).length = g.length
  | [], g, _ => by simp [nmul, length_vsmul]
  | c :: cs, g, h => by
    have hm := length_mulX h
    have hne : mulX g ≠ [] := by simp [mulX]
    simp only [nmul, length_vadd, length_vsmul, length_nmul cs _ hne, hm, Nat.min_self]

/-- `X · g` evaluates to `Y · g(Y)` when `Y^N = −1`. -/
theorem evalAt_mulX {γ : R} {g : List R} (hg : g ≠ []) (hy : ypow γ g.length = (-1, 0)) :
    evalAt γ (mulX g) = pmul γ pY (evalAt γ g) := by
  have hsplit := List.dropLast_concat_getLast hg
  have hlen : g.dropLast.length + 1 = g.length := by
    rw [List.length_dropLast]; have := List.length_pos_iff.mpr hg; omega
  have hl : g.getLastD 0 = g.getLast hg := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hg]; rfl
  have he : evalAt γ g = padd (evalAt γ g.dropLast)
      (pmul γ (ypow γ g.dropLast.length) (evalAt γ [g.getLast hg])) := by
    conv => lhs; rw [← hsplit]
    exact evalAt_append γ _ _
  have hy' : pmul γ pY (ypow γ g.dropLast.length) = (-1, 0) := by
    rw [← hy, ← hlen]; rfl
  simp only [mulX, evalAt, hl]
  rw [he]
  simp only [evalAt, padd, pmul, pY] at hy' ⊢
  obtain ⟨h1, h2⟩ := Prod.mk.inj hy'
  apply Prod.ext <;> simp <;> grind

/-- Evaluation turns `R[X]/(X^N + 1)`'s product into `R[Y]/(Y² − γ)`'s, when `Y^N = −1`
there. -/
theorem evalAt_nmul {γ : R} {N : Nat} (hy : ypow γ N = (-1, 0)) :
    ∀ (cs g : List R), g.length = N → g ≠ [] →
      evalAt γ (nmul cs g) = pmul γ (evalAt γ cs) (evalAt γ g)
  | [], g, _, _ => by
    simp only [nmul, evalAt_vsmul, evalAt, psmul, pmul]
    apply Prod.ext <;> simp <;> grind
  | c :: cs, g, hN, hne => by
    have hm := length_mulX hne
    have hne' : mulX g ≠ [] := by simp [mulX]
    simp only [nmul]
    rw [evalAt_vadd γ _ _ (by rw [length_vsmul, length_nmul _ _ hne', hm]), evalAt_vsmul,
      evalAt_nmul hy cs (mulX g) (by rw [hm, hN]) hne', evalAt_mulX hne (by rw [hN]; exact hy)]
    simp only [evalAt, padd, psmul, pmul, pY]
    apply Prod.ext <;> simp <;> grind

/-! ## MultiplyNTTs -/

/-- FIPS 203 Algorithm 11, MultiplyNTTs, with `γₜ = gs[t]`. -/
def baseMul : List R → List R → List R → List R
  | g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs =>
    (pmul g (a0, a1) (b0, b1)).1 :: (pmul g (a0, a1) (b0, b1)).2 :: baseMul gs as bs
  | _, _, _ => []

/-- A two-element block as a pair. -/
def toPair : List R → R × R
  | x :: y :: _ => (x, y)
  | _ => (0, 0)

theorem evalAt_pair (γ x y : R) : evalAt γ [x, y] = (x, y) := by
  simp only [evalAt, padd, pmul, pY]; apply Prod.ext <;> simp <;> grind

theorem chunk_baseMul : ∀ (t : Nat) (gs a b : List R), t < gs.length →
    2 * gs.length ≤ a.length → 2 * gs.length ≤ b.length →
    toPair (chunk 2 t (baseMul gs a b))
      = pmul (gs.getD t 0) (toPair (chunk 2 t a)) (toPair (chunk 2 t b))
  | _, [], _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | t, g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs, ht, ha, hb => by
    cases t with
    | zero => simp [baseMul, chunk_zero, toPair]
    | succ t =>
      simp only [baseMul, chunk_succ, List.drop_succ_cons, List.drop_zero, List.getD_cons_succ]
      exact chunk_baseMul t gs as bs (by simpa using ht) (by simp at ha; omega)
        (by simp at hb; omega)
  | _, _ :: _, [], _, _, ha, _ => by simp at ha
  | _, _ :: _, [_], _, _, ha, _ => by simp at ha; omega
  | _, _ :: _, _ :: _ :: _, [], _, _, hb => by simp at hb
  | _, _ :: _, _ :: _ :: _, [_], _, _, hb => by simp at hb; omega

theorem length_baseMul : ∀ (gs a b : List R), 2 * gs.length ≤ a.length →
    2 * gs.length ≤ b.length → (baseMul gs a b).length = 2 * gs.length
  | [], _, _, _, _ => by simp [baseMul]
  | g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs, ha, hb => by
    simp only [baseMul, List.length_cons]
    rw [length_baseMul gs as bs (by simp at ha; omega) (by simp at hb; omega)]; omega
  | _ :: _, [], _, ha, _ => by simp at ha
  | _ :: _, [_], _, ha, _ => by simp at ha; omega
  | _ :: _, _ :: _ :: _, [], _, hb => by simp at hb
  | _ :: _, _ :: _ :: _, [_], _, hb => by simp at hb; omega

/-- Two lists of length `2n` that agree on every two-element block are equal. -/
theorem eq_of_chunks : ∀ (n : Nat) (x y : List R), x.length = 2 * n → y.length = 2 * n →
    (∀ t < n, toPair (chunk 2 t x) = toPair (chunk 2 t y)) → x = y
  | 0, x, y, hx, hy, _ => by
    rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
  | n + 1, x0 :: x1 :: xs, y0 :: y1 :: ys, hx, hy, h => by
    have h0 := h 0 (by omega)
    simp only [chunk_zero, List.take_succ_cons, List.take_zero, toPair] at h0
    obtain ⟨e0, e1⟩ := Prod.mk.inj h0
    rw [e0, e1, eq_of_chunks n xs ys (by simp at hx; omega) (by simp at hy; omega) (fun t ht => by
      have := h (t + 1) (by omega)
      simpa [chunk_succ] using this)]
  | n + 1, [], _, hx, _, _ => by simp at hx
  | n + 1, [_], _, hx, _, _ => by simp at hx; omega
  | n + 1, _ :: _ :: _, [], _, hy, _ => by simp at hy
  | n + 1, _ :: _ :: _, [_], _, hy, _ => by simp at hy; omega

/-! ## All layers -/

/-- The number of roots the layers `lens` take. -/
def counts (N : Nat) : List Nat → Nat
  | [] => 0
  | len :: lens => N / (2 * len) + counts N lens

theorem layers_append (blk : R → Nat → List R → List R) (N : Nat) :
    ∀ (xs ys : List Nat) (r f : List R),
      layers blk N (xs ++ ys) r f = layers blk N ys (r.drop (counts N xs)) (layers blk N xs r f)
  | [], ys, r, f => by simp [layers, counts]
  | x :: xs, ys, r, f => by
    simp only [List.cons_append, layers, counts]
    rw [layers_append blk N xs ys, List.drop_drop]

/-- What the inverse of the layers `lens` needs: each inverse layer's roots,
taken in reverse layer order, are inverse to its forward layer's. -/
def CancelRoots (N : Nat) : List Nat → List R → List R → Prop
  | [], _, _ => True
  | len :: lens, r, ir =>
    InvPairs (N / (2 * len)) (ir.drop (counts N lens.reverse)) r ∧
      CancelRoots N lens (r.drop (N / (2 * len))) ir

theorem vsmul_vsmul_mul (a b : R) (v : List R) : vsmul a (vsmul b v) = vsmul (a * b) v := by
  simp only [vsmul, List.map_map]; congr 1; funext x; simp only [Function.comp]; grind

/-- The inverse layers undo the forward layers, up to `2^k` for `k` layers. -/
theorem layers_cancel (N : Nat) :
    ∀ (lens : List Nat) (r ir f : List R), Fits N lens → f.length = N → CancelRoots N lens r ir →
      layers invNttBlock N lens.reverse ir (layers nttBlock N lens r f)
        = vsmul ((2 : R) ^ lens.length) f
  | [], _, _, f, _, _, _ => by
    simp only [List.reverse_nil, layers, List.length_nil]
    simp only [vsmul]; conv => lhs; rw [← List.map_id f]
    congr 1; funext x; simp; grind
  | len :: lens, r, ir, f, hfit, hf, ⟨hp, hc⟩ => by
    have hl := hfit len (by simp)
    have hfit' : Fits N lens := fun l hl' => hfit l (by simp [hl'])
    have hL := length_layer nttBlock_linear len (N / (2 * len)) r f (by rw [hf, hl])
    simp only [List.reverse_cons, layers]
    rw [layers_append, layers_cancel N lens _ ir _ hfit' (by rw [hL, hf]) hc]
    simp only [layers]
    rw [layer_smul invNttBlock_linear len _ _ _ _ (by rw [hL, hf, hl]),
      layer_cancel len _ _ _ _ hp (by rw [hf, hl]), vsmul_vsmul_mul, List.length_cons]
    congr 1; grind

theorem ypow_two_mul (γ : R) : ∀ k : Nat, ypow γ (2 * k) = (γ ^ k, 0)
  | 0 => by simp [ypow, Semiring.pow_zero]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [ypow, ypow_two_mul γ k, pmul, pY, Semiring.pow_succ]
    apply Prod.ext <;> simp <;> grind

theorem vsmul_one (v : List R) : vsmul 1 v = v := by
  simp only [vsmul]; conv => rhs; rw [← List.map_id v]
  congr 1; funext x; simp; grind

/-! ## The forward layers undo the inverse layers -/

theorem smul_vsub_comm {z z' : R} (hz : z * z' = 1) :
    ∀ (a b : List R), a.length = b.length →
      vadd (vadd a b) (vsmul z (vsmul z' (vsub a b))) = vsmul 2 a
  | x :: xs, y :: ys, h => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := smul_vsub_comm hz xs ys (by simpa using h)
    simp only [vsmul, List.map_map] at this
    simp only [List.map_map]
    rw [this]; congr 1; grind
  | [], [], _ => by simp [vadd, vsub, vsmul]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem vsub_smul_comm {z z' : R} (hz : z * z' = 1) :
    ∀ (a b : List R), a.length = b.length →
      vsub (vadd a b) (vsmul z (vsmul z' (vsub a b))) = vsmul 2 b
  | x :: xs, y :: ys, h => by
    simp only [vadd, vsub, vsmul, List.map_cons] at *
    have := vsub_smul_comm hz xs ys (by simpa using h)
    simp only [vsmul, List.map_map] at this
    simp only [List.map_map]
    rw [this]; congr 1; grind
  | [], [], _ => by simp [vadd, vsub, vsmul]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem nttBlock_invNttBlock {z z' : R} (hz : z * z' = 1) (len : Nat) (blk : List R)
    (h : blk.length = 2 * len) : nttBlock z len (invNttBlock z' len blk) = vsmul 2 blk := by
  have ha : (blk.take len).length = len := by simp [h]; omega
  have hb : (blk.drop len).length = len := by simp [h]; omega
  have hl : (vadd (blk.take len) (blk.drop len)).length = len := by
    simp [length_vadd, ha, hb]
  simp only [nttBlock, invNttBlock, take_append_of_length hl, drop_append_of_length hl]
  rw [smul_vsub_comm hz _ _ (by rw [ha, hb]), vsub_smul_comm hz _ _ (by rw [ha, hb]),
    ← vsmul_append, List.take_append_drop]

theorem InvPairs.symm {m : Nat} {a b : List R} (h : InvPairs m a b) : InvPairs m b a :=
  fun j hj => by have := h j hj; grind

theorem layer_cancel' (len : Nat) :
    ∀ m (r ir f : List R), InvPairs m r ir → f.length = m * (2 * len) →
      layer nttBlock len m r (layer invNttBlock len m ir f) = vsmul 2 f
  | 0, _, _, f, _, h => by
    simp only [layer]
    have : f = [] := List.eq_nil_of_length_eq_zero (by rw [h, Nat.zero_mul])
    subst this; rfl
  | m + 1, r, ir, f, hp0, h => by
    have hz : r.headD 0 * ir.headD 0 = 1 := by
      rw [headD_eq_getD, headD_eq_getD]; exact hp0 0 (by omega)
    have hp : InvPairs m r.tail ir.tail := fun j hj => by
      rw [tail_getD, tail_getD]; exact hp0 (j + 1) (by omega)
    have h1 : (f.take (2 * len)).length = 2 * len := length_take_block h
    have hb := invNttBlock_linear.length (ir.headD 0) len _ h1
    simp only [layer, take_append_of_length hb, drop_append_of_length hb]
    rw [nttBlock_invNttBlock hz len _ h1, layer_cancel' len m _ _ _ hp (length_drop_block h),
      ← vsmul_append, List.take_append_drop]

/-- The forward layers undo the inverse layers, up to `2^k` for `k` layers. -/
theorem layers_cancel' (N : Nat) :
    ∀ (lens : List Nat) (r ir f : List R), Fits N lens → f.length = N → CancelRoots N lens r ir →
      layers nttBlock N lens r (layers invNttBlock N lens.reverse ir f)
        = vsmul ((2 : R) ^ lens.length) f
  | [], _, _, f, _, _, _ => by
    simp only [List.reverse_nil, layers, List.length_nil]
    simp only [vsmul]; conv => lhs; rw [← List.map_id f]
    congr 1; funext x; simp; grind
  | len :: lens, r, ir, f, hfit, hf, ⟨hp, hc⟩ => by
    have hl := hfit len (by simp)
    have hfit' : Fits N lens := fun l hl' => hfit l (by simp [hl'])
    have hfitr : Fits N lens.reverse := fun l hl' => hfit' l (List.mem_reverse.mp hl')
    have hI := length_layers invNttBlock_linear N lens.reverse ir f hfitr hf
    simp only [List.reverse_cons]
    rw [layers_append]
    simp only [layers]
    rw [layer_cancel' len _ _ _ _ hp.symm (by rw [hI, hl]),
      layers_smul nttBlock_linear N _ _ _ _ hfit' hI, layers_cancel' N lens _ ir _ hfit' hf hc,
      vsmul_vsmul_mul, List.length_cons]
    congr 1; grind

/-! ## The algebra of MultiplyNTTs -/

theorem baseMul_comm : ∀ (gs a b : List R), baseMul gs a b = baseMul gs b a
  | g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs => by
    simp only [baseMul, pmul, baseMul_comm gs as bs]
    congr 1
    · grind
    · congr 1; grind
  | [], _, _ => by simp [baseMul]
  | _ :: _, [], b => by cases b with | nil => rfl | cons x b => cases b <;> rfl
  | _ :: _, [_], b => by cases b with | nil => rfl | cons x b => cases b <;> rfl
  | _ :: _, _ :: _ :: _, [] => rfl
  | _ :: _, _ :: _ :: _, [_] => rfl

theorem baseMul_assoc : ∀ (gs a b c : List R), 2 * gs.length ≤ a.length →
    2 * gs.length ≤ b.length → 2 * gs.length ≤ c.length →
    baseMul gs (baseMul gs a b) c = baseMul gs a (baseMul gs b c)
  | [], _, _, _, _, _, _ => by simp [baseMul]
  | g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs, c0 :: c1 :: cs, ha, hb, hc => by
    simp only [baseMul, pmul]
    rw [baseMul_assoc gs as bs cs (by simp at ha; omega) (by simp at hb; omega)
      (by simp at hc; omega)]
    congr 1
    · grind
    · congr 1; grind
  | _ :: _, [], _, _, ha, _, _ => by simp at ha
  | _ :: _, [_], _, _, ha, _, _ => by simp at ha; omega
  | _ :: _, _ :: _ :: _, [], _, _, hb, _ => by simp at hb
  | _ :: _, _ :: _ :: _, [_], _, _, hb, _ => by simp at hb; omega
  | _ :: _, _ :: _ :: _, _ :: _ :: _, [], _, _, hc => by simp at hc
  | _ :: _, _ :: _ :: _, _ :: _ :: _, [_], _, _, hc => by simp at hc; omega

theorem baseMul_vadd_left : ∀ (gs a b c : List R), 2 * gs.length ≤ a.length →
    2 * gs.length ≤ b.length → 2 * gs.length ≤ c.length →
    baseMul gs (vadd a b) c = vadd (baseMul gs a c) (baseMul gs b c)
  | [], _, _, _, _, _, _ => by simp [baseMul, vadd]
  | g :: gs, a0 :: a1 :: as, b0 :: b1 :: bs, c0 :: c1 :: cs, ha, hb, hc => by
    simp only [vadd, baseMul, pmul]
    rw [baseMul_vadd_left gs as bs cs (by simp at ha; omega) (by simp at hb; omega)
      (by simp at hc; omega)]
    congr 1
    · grind
    · congr 1; grind
  | _ :: _, [], _, _, ha, _, _ => by simp at ha
  | _ :: _, [_], _, _, ha, _, _ => by simp at ha; omega
  | _ :: _, _ :: _ :: _, [], _, _, hb, _ => by simp at hb
  | _ :: _, _ :: _ :: _, [_], _, _, hb, _ => by simp at hb; omega
  | _ :: _, _ :: _ :: _, _ :: _ :: _, [], _, _, hc => by simp at hc
  | _ :: _, _ :: _ :: _, _ :: _ :: _, [_], _, _, hc => by simp at hc; omega

theorem baseMul_vadd_right (gs a b c : List R) (ha : 2 * gs.length ≤ a.length)
    (hb : 2 * gs.length ≤ b.length) (hc : 2 * gs.length ≤ c.length) :
    baseMul gs c (vadd a b) = vadd (baseMul gs c a) (baseMul gs c b) := by
  rw [baseMul_comm, baseMul_vadd_left gs a b c ha hb hc, baseMul_comm gs a, baseMul_comm gs b]

/-! ## Vector sums -/

/-- The zero vector of length `n`. -/
def zeros (n : Nat) : List R := List.replicate n 0

theorem length_zeros (n : Nat) : (zeros (R := R) n).length = n := by simp [zeros]

theorem vadd_comm : ∀ (a b : List R), vadd a b = vadd b a
  | x :: xs, y :: ys => by simp only [vadd, vadd_comm xs ys]; congr 1; grind
  | [], b => by cases b <;> rfl
  | _ :: _, [] => rfl

theorem vadd_assoc : ∀ (a b c : List R), vadd (vadd a b) c = vadd a (vadd b c)
  | x :: xs, y :: ys, z :: zs => by simp only [vadd, vadd_assoc xs ys zs]; congr 1; grind
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => by simp [vadd]

theorem vadd_zeros : ∀ (a : List R), vadd a (zeros a.length) = a
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, zeros, List.replicate_succ, vadd] at *
    have := vadd_zeros xs; simp only [zeros] at this
    rw [this]; congr 1; grind

theorem zeros_vadd (a : List R) : vadd (zeros a.length) a = a := by rw [vadd_comm, vadd_zeros]

theorem vsub_eq_vadd_neg : ∀ (a b : List R), vsub a b = vadd a (vsmul (-1) b)
  | x :: xs, y :: ys => by
    simp only [vsub, vadd, vsmul, List.map_cons]
    have := vsub_eq_vadd_neg xs ys; simp only [vsmul] at this
    rw [this]; congr 1; grind
  | [], _ => by simp [vsub, vadd]
  | _ :: _, [] => by simp [vsub, vadd, vsmul]

theorem length_baseMul_eq (gs a b : List R) (ha : a.length = 2 * gs.length)
    (hb : b.length = 2 * gs.length) : (baseMul gs a b).length = 2 * gs.length :=
  length_baseMul gs a b (by omega) (by omega)

/-- `Σ xᵢ`, from the zero vector of length `n`. -/
def vsum (n : Nat) (xs : List (List R)) : List R := xs.foldl vadd (zeros n)

theorem vsum_cons (n : Nat) (x : List R) (xs : List (List R)) (_hx : x.length = n)
    (hxs : ∀ y ∈ xs, y.length = n) : vsum n (x :: xs) = vadd x (vsum n xs) := by
  simp only [vsum, List.foldl_cons]
  suffices h : ∀ (acc : List R), acc.length = n →
      xs.foldl vadd (vadd acc x) = vadd x (xs.foldl vadd acc) by
    exact h _ (length_zeros n)
  intro acc hacc
  induction xs generalizing acc with
  | nil => simp [vadd_comm]
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hy : y.length = n := hxs y (by simp)
    rw [vadd_assoc, vadd_comm x y, ← vadd_assoc,
      ih (fun z hz => hxs z (by simp [hz])) _ (by simp [length_vadd, hacc, hy])]

end Spec.Ntt
