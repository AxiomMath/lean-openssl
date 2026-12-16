module

public import MlKemAuxiliary
public import NttKpke
import all MlKemAuxiliary
import all Butterfly

/-!
# NTT⁻¹ and the NTT are inverse to each other

`theory/ntt/` proves the theorems for block-recursive layers over lists of `GF(3329)`, so each
pass of FIPS 203's NTT and NTT⁻¹ is shown to be such a layer.
-/

namespace Spec.MlKem.Proofs

open Spec.Ntt (layer nttBlock invNttBlock chunk length_chunk chunk_layer length_layer
  nttBlock_linear invNttBlock_linear vadd vsub vsmul length_vadd length_vsub length_vsmul)
open Spec.Ntt.MlKem (F zetas izetas ninv getD_vadd getD_vsub getD_vsmul ext_getD getD_drop)
open Spec.Fips203 (Zq Rq Tq ζ BitRev7 NTTLayer NTTInvLayer NTT NTTInv)

/-! ## Arithmetic -/

theorem two_mul_two_pow_mul_two_pow (l : Fin 7) :
    2 * 2 ^ (7 - (l : Nat)) * 2 ^ (l : Nat) = 256 := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega : (l : Nat) ≤ 7)]

theorem two_mul_two_pow_succ_mul_two_pow (l : Fin 7) :
    2 * 2 ^ ((l : Nat) + 1) * 2 ^ (6 - (l : Nat)) = 256 := by
  rw [Nat.mul_assoc, ← Nat.pow_add, show (l : Nat) + 1 + (6 - (l : Nat)) = 7 by omega]

/-! ## Lists -/

theorem getD_take (l : List F) {n j : Nat} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_chunk (k b o : Nat) (u : List F) (h : o < k) :
    (chunk k b u).getD o 0 = u.getD (k * b + o) 0 := by
  simp only [chunk]
  rw [getD_take _ h, getD_drop]

theorem getD_append_left (a b : List F) {i : Nat} (h : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (a b : List F) {i : Nat} (h : a.length ≤ i) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Entry `i` of a layer: entry `i mod 2·len` of block `⌊i / 2·len⌋`'s
butterfly. -/
theorem layer_getD {blk : F → Nat → List F → List F} (hb : Spec.Ntt.LinearBlock blk)
    (len m : Nat) (roots x : List F) (hx : x.length = m * (2 * len)) (i : Nat)
    (hi : i < m * (2 * len)) :
    (layer blk len m roots x).getD i 0 =
      (blk (roots.getD (i / (2 * len)) 0) len (chunk (2 * len) (i / (2 * len)) x)).getD
        (i % (2 * len)) 0 := by
  have hk : 0 < 2 * len := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hi; omega
  have hb' : i / (2 * len) < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  rw [← chunk_layer hb len _ m roots x hb' hx, getD_chunk _ _ _ _ (Nat.mod_lt _ hk),
    Nat.div_add_mod]

theorem nttBlock_getD (z : F) (len : Nat) (c : List F) (hc : c.length = 2 * len) {o : Nat}
    (ho : o < 2 * len) :
    (nttBlock z len c).getD o 0 =
      if o < len then c.getD o 0 + z * c.getD (o + len) 0 else c.getD (o - len) 0 - z * c.getD o 0 := by
  have hA : (vadd (c.take len) (vsmul z (c.drop len))).length = len := by
    simp [length_vadd, length_vsmul, hc]; omega
  simp only [nttBlock]
  by_cases h : o < len
  · rw [getD_append_left _ _ (by rw [hA]; exact h), getD_vadd _ _ _ (by simp [hc]; omega)
      (by simp [length_vsmul, hc]; omega), getD_vsmul _ _ _ (by simp [hc]; omega), getD_take _ h,
      getD_drop]
    simp only [h, ↓reduceIte, Nat.add_comm len o]
  · rw [getD_append_right _ _ (by rw [hA]; omega), hA, getD_vsub _ _ _ (by simp [hc]; omega)
      (by simp [length_vsmul, hc]; omega), getD_vsmul _ _ _ (by simp [hc]; omega),
      getD_take _ (by omega), getD_drop, show len + (o - len) = o by omega]
    simp only [h, ↓reduceIte]

theorem invNttBlock_getD (z : F) (len : Nat) (c : List F) (hc : c.length = 2 * len) {o : Nat}
    (ho : o < 2 * len) :
    (invNttBlock z len c).getD o 0 =
      if o < len then c.getD o 0 + c.getD (o + len) 0 else z * (c.getD (o - len) 0 - c.getD o 0) := by
  have hA : (vadd (c.take len) (c.drop len)).length = len := by
    simp [length_vadd, hc]; omega
  simp only [invNttBlock]
  by_cases h : o < len
  · rw [getD_append_left _ _ (by rw [hA]; exact h), getD_vadd _ _ _ (by simp [hc]; omega)
      (by simp [hc]; omega), getD_take _ h, getD_drop]
    simp only [h, ↓reduceIte, Nat.add_comm len o]
  · rw [getD_append_right _ _ (by rw [hA]; omega), hA,
      getD_vsmul _ _ _ (by simp [length_vsub, hc]; omega),
      getD_vsub _ _ _ (by simp [hc]; omega) (by simp [hc]; omega),
      getD_take _ (by omega), getD_drop, show len + (o - len) = o by omega]
    simp only [h, ↓reduceIte]

/-! ## Polynomials as lists of `GF(3329)` -/

/-- A polynomial's coefficients as a list over `theory/ntt/`'s `GF(3329)`
(`Zq` and `GF 3329` are both `Fin 3329`). -/
@[expose] public def L (f : Vector Zq 256) : List F := f.toList

theorem length_L (f : Vector Zq 256) : (L f).length = 256 := Vector.length_toList

theorem L_inj {f g : Vector Zq 256} (h : L f = L g) : f = g := Vector.toList_inj.mp h

/-- Entry `i` of a polynomial, read in its list. -/
theorem vget (f : Vector Zq 256) (i : Nat) (h : i < 256) : (L f).getD i 0 = f[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_L]; exact h),
    Option.getD_some]
  rfl

/-- ζ^BitRev₇(i), as a function of a natural number below 128. -/
@[expose] public def zr (i : Nat) : Zq := ζ ^ (BitRev7 (Fin.ofNat 128 i)).val

/-- `theory/ntt/`'s roots are FIPS 203's `ζ^BitRev₇(i)`. -/
theorem zetas_zr : ∀ i, i < 128 → Fin.val (n := Spec.Fips203.q) (zetas.getD i 0) = (zr i).val := by
  decide +kernel

theorem zetas_getD_zr {i : Nat} (h : i < 128) : zetas.getD i 0 = zr i := Fin.ext (zetas_zr i h)

/-- `theory/ntt/`'s inverse roots are their negatives, in the order of use. -/
theorem izetas_getD {i : Nat} (h : i < 127) : izetas.getD (i + 1) 0 = -(zr (127 - i)) := by
  rw [← zetas_getD_zr (i := 127 - i) (by omega)]
  simp [izetas, List.getD_eq_getElem?_getD, h]
  rfl

theorem neg_mul_sub (z a b : F) : -z * (b - a) = z * (a - b) := by grind

/-! ## The passes -/

/-- Pass `l` of Algorithm 9 is a layer of `theory/ntt/`'s butterflies,
with `len = 2^(7−l)`, `2^l` blocks and roots `ζ^BitRev₇(2^l + b)`. -/
theorem NTTLayer_L (l : Fin 7) (len m : Nat) (hlen : len = 2 ^ (7 - (l : Nat)))
    (hm : m = 2 ^ (l : Nat)) (R : List F) (hR : ∀ b, b < m → R.getD b 0 = zr (m + b)) (f : Rq) :
    L (NTTLayer l f) = layer nttBlock len m R (L f) := by
  have hx : (L f).length = m * (2 * len) := by
    rw [length_L, hlen, hm, Nat.mul_comm, two_mul_two_pow_mul_two_pow]
  refine ext_getD ?_ ?_
  · rw [length_L, length_layer nttBlock_linear _ _ _ _ hx, length_L]
  intro i hi
  rw [length_L] at hi
  have hk : 0 < 2 * len := by rw [hlen]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hb : i / (2 * len) < m :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hx, length_L]; exact hi)
  have hblk : 2 * len * (i / (2 * len)) + 2 * len ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * len) hb
    rw [Nat.mul_succ] at this
    rw [← length_L f, hx, Nat.mul_comm m]
    exact this
  have hc : (chunk (2 * len) (i / (2 * len)) (L f)).length = 2 * len :=
    length_chunk (by rw [Nat.mul_succ, length_L]; exact hblk)
  have hdm := Nat.div_add_mod i (2 * len)
  have hmod := Nat.mod_lt i hk
  rw [vget (NTTLayer l f) i hi,
    layer_getD nttBlock_linear len m R _ hx i (by rw [← hx, length_L]; exact hi),
    nttBlock_getD _ _ _ hc (Nat.mod_lt _ hk), hR _ hb]
  by_cases h : i % (2 * len) < len
  · rw [ite_eq_left h, getD_chunk _ _ _ _ (Nat.mod_lt _ hk),
      getD_chunk _ _ _ _ (show i % (2 * len) + len < 2 * len by omega), hdm,
      show 2 * len * (i / (2 * len)) + (i % (2 * len) + len) = i + len by omega,
      vget f i hi, vget f (i + len) (by omega)]
    simp only [NTTLayer, Spec.butterflyLayer, Vector.getElem_cast, Vector.getElem_flatten,
      Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_map, ← hlen, ← hm, ← Nat.two_mul,
      h, ↓reduceDIte, Nat.mul_comm (i / (2 * len)), hdm, zr]
    rfl
  · rw [ite_eq_right h, getD_chunk _ _ _ _ (Nat.mod_lt _ hk),
      getD_chunk _ _ _ _ (show i % (2 * len) - len < 2 * len by omega), hdm,
      show 2 * len * (i / (2 * len)) + (i % (2 * len) - len) = i - len by omega,
      vget f i hi, vget f (i - len) (by omega)]
    have hoff : 2 * len * (i / (2 * len)) + (i % (2 * len) - len) = i - len := by omega
    simp only [NTTLayer, Spec.butterflyLayer, Vector.getElem_cast, Vector.getElem_flatten,
      Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_map, ← hlen, ← hm, ← Nat.two_mul,
      h, ↓reduceDIte, Nat.mul_comm (i / (2 * len)), hoff, Nat.sub_add_cancel (by omega : len ≤ i), zr]
    rfl

/-- Pass `l` of Algorithm 10 is a layer of `theory/ntt/`'s inverse
butterflies, with `len = 2^(l+1)`, `2^(6−l)` blocks and roots
`−ζ^BitRev₇(2^(7−l) − 1 − b)`. -/
theorem NTTInvLayer_L (l : Fin 7) (len m P : Nat) (hlen : len = 2 ^ ((l : Nat) + 1))
    (hm : m = 2 ^ (6 - (l : Nat))) (hP : P = 2 ^ (7 - (l : Nat))) (R : List F)
    (hR : ∀ b, b < m → R.getD b 0 = -(zr (P - 1 - b))) (f : Tq) :
    L (NTTInvLayer l f) = layer invNttBlock len m R (L f) := by
  have hx : (L f).length = m * (2 * len) := by
    rw [length_L, hlen, hm, Nat.mul_comm, two_mul_two_pow_succ_mul_two_pow]
  refine ext_getD ?_ ?_
  · rw [length_L, length_layer invNttBlock_linear _ _ _ _ hx, length_L]
  intro i hi
  rw [length_L] at hi
  have hk : 0 < 2 * len := by rw [hlen]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hb : i / (2 * len) < m :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hx, length_L]; exact hi)
  have hblk : 2 * len * (i / (2 * len)) + 2 * len ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * len) hb
    rw [Nat.mul_succ] at this
    rw [← length_L f, hx, Nat.mul_comm m]
    exact this
  have hc : (chunk (2 * len) (i / (2 * len)) (L f)).length = 2 * len :=
    length_chunk (by rw [Nat.mul_succ, length_L]; exact hblk)
  have hdm := Nat.div_add_mod i (2 * len)
  have hmod := Nat.mod_lt i hk
  rw [vget (NTTInvLayer l f) i hi,
    layer_getD invNttBlock_linear len m R _ hx i (by rw [← hx, length_L]; exact hi),
    invNttBlock_getD _ _ _ hc (Nat.mod_lt _ hk), hR _ hb]
  by_cases h : i % (2 * len) < len
  · rw [ite_eq_left h, getD_chunk _ _ _ _ (Nat.mod_lt _ hk),
      getD_chunk _ _ _ _ (show i % (2 * len) + len < 2 * len by omega), hdm,
      show 2 * len * (i / (2 * len)) + (i % (2 * len) + len) = i + len by omega,
      vget f i hi, vget f (i + len) (by omega)]
    simp only [NTTInvLayer, Spec.butterflyLayer, Vector.getElem_cast, Vector.getElem_flatten,
      Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_map, ← hlen, ← Nat.two_mul,
      h, ↓reduceDIte, Nat.mul_comm (i / (2 * len)), hdm]
    rfl
  · rw [ite_eq_right h, getD_chunk _ _ _ _ (Nat.mod_lt _ hk),
      getD_chunk _ _ _ _ (show i % (2 * len) - len < 2 * len by omega), hdm,
      show 2 * len * (i / (2 * len)) + (i % (2 * len) - len) = i - len by omega,
      vget f i hi, vget f (i - len) (by omega)]
    have hoff : 2 * len * (i / (2 * len)) + (i % (2 * len) - len) = i - len := by omega
    simp only [NTTInvLayer, Spec.butterflyLayer, Vector.getElem_cast, Vector.getElem_flatten,
      Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_map, ← hlen, ← hP, ← Nat.two_mul,
      h, ↓reduceDIte, Nat.mul_comm (i / (2 * len)), hoff, Nat.sub_add_cancel (by omega : len ≤ i), zr]
    exact (neg_mul_sub _ _ _).symm

/-! ## The algorithms -/

theorem fwd_roots (m : Nat) (hm : m ≤ 64) : ∀ b, b < m → (zetas.drop m).getD b 0 = zr (m + b) :=
  fun b hb => by rw [getD_drop, zetas_getD_zr (by omega)]

theorem inv_roots (off m P : Nat) (h1 : off + P = 129) (hm : 2 * m = P) :
    ∀ b, b < m → (izetas.drop off).getD b 0 = -(zr (P - 1 - b)) := fun b hb => by
  rw [getD_drop, show off + b = off - 1 + b + 1 by omega, izetas_getD (by omega),
    show 127 - (off - 1 + b) = P - 1 - b by omega]

theorem invNtt_eq (h : List F) : Spec.Ntt.invNtt izetas ninv h =
    vsmul ninv (layer invNttBlock 128 1 (izetas.drop 127) (layer invNttBlock 64 2 (izetas.drop 125)
      (layer invNttBlock 32 4 (izetas.drop 121) (layer invNttBlock 16 8 (izetas.drop 113)
        (layer invNttBlock 8 16 (izetas.drop 97) (layer invNttBlock 4 32 (izetas.drop 65)
          (layer invNttBlock 2 64 (izetas.drop 1) h))))))) := by
  simp only [Spec.Ntt.invNtt, Spec.Ntt.layers, ← List.drop_one, List.drop_drop]

/-- Algorithm 9 is `theory/ntt/`'s `ntt`. -/
theorem NTT_L (f : Rq) : L (NTT f) = Spec.Ntt.ntt zetas (L f) := by
  rw [Spec.Ntt.MlKem.ntt_eq]
  change L (NTTLayer 6 (NTTLayer 5 (NTTLayer 4 (NTTLayer 3 (NTTLayer 2 (NTTLayer 1 (NTTLayer 0 f))))))) = _
  rw [NTTLayer_L 6 2 64 rfl rfl _ (fwd_roots 64 (by decide)),
    NTTLayer_L 5 4 32 rfl rfl _ (fwd_roots 32 (by decide)),
    NTTLayer_L 4 8 16 rfl rfl _ (fwd_roots 16 (by decide)),
    NTTLayer_L 3 16 8 rfl rfl _ (fwd_roots 8 (by decide)),
    NTTLayer_L 2 32 4 rfl rfl _ (fwd_roots 4 (by decide)),
    NTTLayer_L 1 64 2 rfl rfl _ (fwd_roots 2 (by decide)),
    NTTLayer_L 0 128 1 rfl rfl _ (fwd_roots 1 (by decide))]

theorem ninv_eq : @Eq Zq ninv 3303 := Fin.ext (by decide : Fin.val (n := Spec.Fips203.q) ninv = 3303)

theorem L_map_mul (v : Vector Zq 256) : L (v.map (· * 3303)) = vsmul ninv (L v) := by
  unfold L vsmul
  rw [Vector.toList_map]
  apply List.map_congr_left
  intro a _
  rw [ninv_eq]
  exact Fin.mul_comm a 3303

/-- Algorithm 10 is `theory/ntt/`'s `invNtt` with its inverse roots and
`128⁻¹ = 3303`. -/
theorem NTTInv_L (f : Tq) : L (NTTInv f) = Spec.Ntt.invNtt izetas ninv (L f) := by
  rw [invNtt_eq]
  change L ((NTTInvLayer 6 (NTTInvLayer 5 (NTTInvLayer 4 (NTTInvLayer 3 (NTTInvLayer 2
    (NTTInvLayer 1 (NTTInvLayer 0 f))))))).map (· * 3303)) = _
  rw [L_map_mul,
    NTTInvLayer_L 6 128 1 2 rfl rfl rfl _ (inv_roots 127 1 2 rfl rfl),
    NTTInvLayer_L 5 64 2 4 rfl rfl rfl _ (inv_roots 125 2 4 rfl rfl),
    NTTInvLayer_L 4 32 4 8 rfl rfl rfl _ (inv_roots 121 4 8 rfl rfl),
    NTTInvLayer_L 3 16 8 16 rfl rfl rfl _ (inv_roots 113 8 16 rfl rfl),
    NTTInvLayer_L 2 8 16 32 rfl rfl rfl _ (inv_roots 97 16 32 rfl rfl),
    NTTInvLayer_L 1 4 32 64 rfl rfl rfl _ (inv_roots 65 32 64 rfl rfl),
    NTTInvLayer_L 0 2 64 128 rfl rfl rfl _ (inv_roots 1 64 128 rfl rfl)]

end Spec.MlKem.Proofs

namespace Spec.Fips203

open Spec.MlKem.Proofs

/-- `NTT⁻¹(NTT(f)) = f` for every `f ∈ R_q`. -/
public theorem NTTInv_NTT (f : Rq) : NTTInv (NTT f) = f :=
  L_inj (by rw [NTTInv_L, NTT_L, Spec.Ntt.MlKem.invNtt_ntt _ (length_L f)])

/-- `NTT(NTT⁻¹(f̂)) = f̂` for every `f̂ ∈ T_q`. -/
public theorem NTT_NTTInv (f : Tq) : NTT (NTTInv f) = f :=
  L_inj (by rw [NTT_L, NTTInv_L, Spec.Ntt.MlKem.ntt_invNtt _ (length_L f)])

end Spec.Fips203
