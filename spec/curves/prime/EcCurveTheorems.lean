module

public import EcCurve
public import ZModTheorems
public import EcGroupWeierstrass
public import EcGroupDoubleAndAdd
public import IntegerEncodingTheorems
import all EcCurve
import all PrimeCurves
import all ZMod
import all ZModTheorems
import all IntegerEncoding
import all CeilDiv
import all Endian

/-!
# Elliptic curves: theorems and examples for `EcCurve.lean`
-/

namespace Spec.Ecdsa

open Spec.PrimeField (GF PrimeModulus)
open Spec.EcGroup
open Spec.ZMod (toGF toGF_inj toGF_add toGF_sub toGF_mul toGF_pow toGF_ofNat toGF_div toGF_natCast)

/-! ## Encoding, and a toy curve

`encodePublicKey` states which octets `decodePublicKey` reads; the TLS client never encodes a
point of these curves. Source: [SEC 1 v2.0](https://www.secg.org/sec1-v2.pdf) §2.3.3 step 3, the
form without point compression.
-/

/-- A curve small enough to compute by hand. -/
def toyCurve : Curve := ⟨17, 2, 2, 5, 1, 19, 1⟩

/-- `04 ‖ X ‖ Y`, or `none` for `O`. -/
public def encodePublicKey (c : Curve) : Point c → Option (List UInt8)
  | .zero => none
  | .some x y =>
    match Spec.Modarith.i2osp x.val c.fieldBytes, Spec.Modarith.i2osp y.val c.fieldBytes with
    | some X, some Y => some (0x04 :: X ++ Y)
    | _, _ => none

/-! ## Theorems -/

/-- `decodePublicKey` reads `P` from exactly the octets that `encodePublicKey` writes for it. -/
public theorem decodePublicKey_eq_some_iff (c : Curve) (bs : List UInt8) (P : Point c) :
    decodePublicKey c bs = some P ↔ encodePublicKey c P = some bs := by
  have val_cast : ∀ x : Nat, x < c.p → (x : ZMod c.p).val = x := fun x hx => Nat.mod_eq_of_lt hx
  have cast_val : ∀ x : ZMod c.p, (x.val : ZMod c.p) = x := fun x =>
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt (n := c.p) x))
  constructor
  · intro h
    match bs, h with
    | w :: rest, h =>
      simp only [decodePublicKey] at h
      split at h
      · next hw =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨rfl, hl⟩, hxp⟩, hyp⟩ := hw
        cases h
        have hx : Spec.Modarith.i2osp (Spec.Modarith.os2ip (rest.take c.fieldBytes)) c.fieldBytes
            = some (rest.take c.fieldBytes) :=
          (Spec.Modarith.i2osp_eq_some_iff _ _ _).2 ⟨by simp; omega, rfl⟩
        have hy : Spec.Modarith.i2osp (Spec.Modarith.os2ip (rest.drop c.fieldBytes)) c.fieldBytes
            = some (rest.drop c.fieldBytes) :=
          (Spec.Modarith.i2osp_eq_some_iff _ _ _).2 ⟨by simp; omega, rfl⟩
        simp only [encodePublicKey, val_cast _ hxp, val_cast _ hyp, hx, hy, List.cons_append,
          List.take_append_drop]
      · cases h
  · intro h
    match P, h with
    | .some x y, h =>
      simp only [encodePublicKey] at h
      split at h
      · next X Y hx hy =>
        cases h
        obtain ⟨hxl, hxv⟩ := (Spec.Modarith.i2osp_eq_some_iff _ _ _).1 hx
        obtain ⟨hyl, hyv⟩ := (Spec.Modarith.i2osp_eq_some_iff _ _ _).1 hy
        have ht : (X ++ Y).take c.fieldBytes = X := by
          rw [← hxl]; exact List.take_left
        have hd : (X ++ Y).drop c.fieldBytes = Y := by
          rw [← hxl]; exact List.drop_left
        have hxp : x.val < c.p := Fin.isLt (n := c.p) x
        have hyp : y.val < c.p := Fin.isLt (n := c.p) y
        rw [List.cons_append]
        simp [decodePublicKey, ht, hd, hxv, hyv, cast_val, hxp, hyp, hxl, hyl]
        omega
      · cases h

/-! ## The group law of theory/ecgroup -/

/-- The checks of SEC 1 §3.1.1.2.1, besides `p` prime, that make the points a group. -/
public class GoodCurve (c : Curve) : Prop where
  three_lt : 3 < c.p
  disc : 4 * c.a ^ 3 + 27 * c.b ^ 2 ≠ 0

public instance : GoodCurve p256 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve p384 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve p224 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve wtls8 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve wtls9 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve p521 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve secp224k1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve secp256k1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve prime239v1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve prime239v2 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve prime239v3 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP224r1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP224t1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP256r1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP256t1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP320r1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP320t1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP384r1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP384t1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP512r1 := ⟨by decide, by decide +kernel⟩

public instance : GoodCurve brainpoolP512t1 := ⟨by decide, by decide +kernel⟩

/-- `y² = x³ + ax + b` over `GF p`. -/
public instance curveW (c : Curve) [hc : GoodCurve c] : WeierstrassCurve (GF c.p) where
  a := toGF c.a
  b := toGF c.b
  two_ne_zero := Spec.PrimeField.GF.two_ne_zero (by have := hc.three_lt; omega)
  three_ne_zero := by
    intro h
    rw [Lean.Grind.Semiring.ofNat_eq_natCast, Spec.PrimeField.GF.eq_zero_iff,
      Spec.PrimeField.GF.val_natCast, Nat.mod_eq_of_lt hc.three_lt] at h
    omega
  disc_ne_zero := by
    intro h
    apply hc.disc
    apply toGF_inj.1
    simp only [toGF_add, toGF_mul, toGF_pow, toGF_ofNat]
    grind

/-- A point, read in `GF p`. -/
public def toW {c : Curve} : Point c → Weierstrass.Point (GF c.p)
  | .zero => .zero
  | .some x y => .aff (toGF x) (toGF y)

/-- `P + Q` is theory/ecgroup's chord-and-tangent rule. -/
public theorem toW_add {c : Curve} [GoodCurve c] (P Q : Point c) :
    toW (P + Q) = Weierstrass.add (toW P) (toW Q) := by
  have ha : (WeierstrassCurve.a : GF c.p) = toGF c.a := rfl
  cases P with
  | zero => cases Q <;> rfl
  | some x₁ y₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ =>
      show toW (Point.add _ _) = _
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ = y₂
        · subst hy
          rw [show toW (Point.some x₁ y₁) = .aff (toGF x₁) (toGF y₁) from rfl,
            Weierstrass.add_self]
          by_cases hy0 : y₁ = 0
          · subst hy0
            simp [Point.add, toW, Weierstrass.dbl]
          · have hY : toGF y₁ ≠ 0 := fun h => hy0 (toGF_inj.1 h)
            have h2 : 2 * y₁ ≠ 0 := fun h => Weierstrass.two_mul_ne_zero hY (toGF_inj.2 h)
            simp only [Point.add, hy0, ne_eq, not_true_eq_false, or_self, and_false, ite_false,
              ite_true, toW, toGF_sub, toGF_mul, toGF_pow]
            rw [toGF_div _ h2, Weierstrass.dbl_of_ne hY]
            simp only [Weierstrass.lineAdd, toGF_add, toGF_mul, toGF_pow, toGF_ofNat, ha,
              Weierstrass.Point.aff.injEq]
            constructor <;> grind
        · have hY : toGF y₁ ≠ toGF y₂ := fun h => hy (toGF_inj.1 h)
          simp [Point.add, hy, toW, Weierstrass.add_aff_of_ne_y hY]
      · have hX : toGF x₁ ≠ toGF x₂ := fun h => hx (toGF_inj.1 h)
        have hd : x₂ - x₁ ≠ 0 := fun h =>
          Weierstrass.sub_ne_zero_of_ne (Ne.symm hX) (toGF_inj.2 h)
        simp only [Point.add, hx, false_and, ite_false, toW, toGF_sub, toGF_mul, toGF_pow]
        rw [toGF_div _ hd, Weierstrass.add_aff_of_ne hX]
        simp only [Weierstrass.lineAdd, toGF_sub, Weierstrass.Point.aff.injEq]
        constructor <;> grind

/-- A point that `onCurve` accepts is on the curve over `GF p`. -/
public theorem onCurve_toW {c : Curve} [GoodCurve c] {P : Point c} (h : onCurve c P = true) :
    Weierstrass.OnCurve (toW P) := by
  cases P with
  | zero => simp [onCurve] at h
  | some x y =>
    simp only [onCurve, decide_eq_true_eq] at h
    have := toGF_inj.2 h
    simp only [toGF_add, toGF_mul, toGF_pow] at this
    show toGF y * toGF y = toGF x * toGF x * toGF x + toGF c.a * toGF x + toGF c.b
    grind

/-- `(k : ZMod n) • P` is `k.val • P`. -/
public theorem smul_zmod {c : Curve} (k : ZMod c.n) (P : Point c) : k • P = k.val • P := by rfl

/-- `k • P` is double-and-add, for `O` and the points on the curve. -/
public theorem smul_eq_doubleAndAdd {c : Curve} [GoodCurve c] {P : Point c}
    (hP : P = 0 ∨ onCurve c P = true) (k : Nat) : k • P = doubleAndAdd k P := by
  have toW_inj : ∀ {P Q : Point c}, toW P = toW Q → P = Q := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [toW, toGF_inj]
  have h0 : Weierstrass.OnCurve (toW (0 : Point c)) := by
    show Weierstrass.OnCurve Weierstrass.Point.zero; trivial
  have hS : Weierstrass.OnCurve (toW P) := by
    rcases hP with rfl | hP
    · exact h0
    · exact onCurve_toW hP
  rw [doubleAndAdd_eq_addTimes (fun Q : Point c => Weierstrass.OnCurve (toW Q)) h0
    (fun x y hx hy => by rw [toW_add]; exact Weierstrass.onCurve_add hx hy)
    (fun x y z hx hy hz => toW_inj (by rw [toW_add, toW_add, toW_add, toW_add,
      Weierstrass.add_assoc hx hy hz]))
    k hS]
  show Point.smul k P = _
  induction k with
  | zero => rfl
  | succ k ih => simp only [Point.smul, addTimes, ih]

/-! ## Compiled code runs double-and-add

A `@[csimp]` lemma acts only on code compiled after it, so these are here, not in tls-reference.
-/

/-- `k • P`, as compiled code runs it. -/
public def Point.smulFast {c : Curve} (k : Nat) (P : Point c) : Point c :=
  if 3 < c.p ∧ 4 * c.a ^ 3 + 27 * c.b ^ 2 ≠ 0 ∧ (P = 0 ∨ onCurve c P = true) then
    doubleAndAdd k P
  else Point.smul k P

public theorem smul_eq_smulFast : @Point.smul = @Point.smulFast := by
  funext c k P
  unfold Point.smulFast
  split
  · rename_i h
    have : GoodCurve c := ⟨h.1, h.2.1⟩
    exact smul_eq_doubleAndAdd h.2.2 k
  · rfl

@[instance_reducible]
public def Point.instSMulNatFast {c : Curve} : SMul Nat (Point c) := ⟨Point.smulFast⟩

@[instance_reducible]
public def Point.instSMulZModNFast {c : Curve} : SMul (ZMod c.n) (Point c) :=
  ⟨fun k P => Point.smulFast k.val P⟩

@[csimp] public theorem instSMulNat_eq : @Point.instSMulNat = @Point.instSMulNatFast := by
  funext c
  rw [Point.instSMulNatFast, ← smul_eq_smulFast]
  rfl

@[csimp] public theorem instSMulZModN_eq : @Point.instSMulZModN = @Point.instSMulZModNFast := by
  funext c
  rw [Point.instSMulZModNFast, ← smul_eq_smulFast]
  rfl

/-! ## Compiled code finds square roots by Tonelli and Shanks -/

/-- `(q, s)` with `n = q * 2 ^ s` and `q` odd, for `0 < n ≤ fuel`. -/
def twoAdic : Nat → Nat → Nat × Nat
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n % 2 = 0 ∧ 0 < n then
      let (q, s) := twoAdic fuel (n / 2)
      (q, s + 1)
    else (n, 0)

/-- The loop of Tonelli and Shanks, with the invariants `c ^ 2 ^ (m - 1) = -1`,
`t ^ 2 ^ (m - 1) = 1` and `r ^ 2 = t α`. -/
def tonelliShanksLoop {p : Nat} [NeZero p] : Nat → Nat → ZMod p → ZMod p → ZMod p → ZMod p
  | 0, _, _, _, r => r
  | fuel + 1, m, c, t, r =>
    if t = 1 then r
    else
      match (List.range m).find? fun i => 0 < i ∧ t ^ 2 ^ i = 1 with
      | some i =>
        let b := c ^ 2 ^ (m - i - 1)
        tonelliShanksLoop fuel i (b * b) (t * b * b) (r * b)
      | none => r

/-- A square root of `α` if `α` is a square and a non-square below 1000 exists; otherwise
anything. -/
def tonelliShanks (p : Nat) [NeZero p] (α : ZMod p) : ZMod p :=
  let (q, s) := twoAdic p (p - 1)
  match (List.range 1000).find? fun (z : Nat) => (z : ZMod p) ^ ((p - 1) / 2) = -1 with
  | some z => tonelliShanksLoop s s ((z : ZMod p) ^ q) (α ^ q) (α ^ ((q + 1) / 2))
  | none => α

/-- `squareRoot?`, as compiled code runs it: the candidate of `tonelliShanks`, checked. -/
public def squareRootFast (c : Curve) (α : ZMod c.p) (parity : Nat) : Option (ZMod c.p) :=
  let β := tonelliShanks c.p α
  if β ^ 2 = α then
    if β.val % 2 = parity then some β else if (-β).val % 2 = parity then some (-β) else none
  else if α ≠ 0 ∧ α ^ ((c.p - 1) / 2) ≠ 1 then none
  else squareRoot? c α parity

@[csimp] public theorem squareRoot?_eq_squareRootFast : @squareRoot? = @squareRootFast := by
  funext c α parity
  have hp := (PrimeModulus.prime (p := c.p))
  have hval : ∀ n, n < c.p → (n : ZMod c.p).val = n := fun n h => Nat.mod_eq_of_lt h
  have hcast : ∀ x : ZMod c.p, (x.val : ZMod c.p) = x := fun x =>
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt (n := c.p) x))
  have hlt : ∀ x : ZMod c.p, x.val < c.p := fun x => Fin.isLt (n := c.p) x
  -- The square roots of `y ^ 2` are `y` and `-y`.
  have hpm : ∀ x y : ZMod c.p, x ^ 2 = y ^ 2 → x = y ∨ x = -y := by
    intro x y h
    have h' : toGF x * toGF x = toGF y * toGF y := by
      have := congrArg toGF h
      simp only [toGF_pow] at this
      grind
    rcases Spec.PrimeField.GF.sq_eq_sq h' with h | h
    · exact .inl (toGF_inj.1 h)
    · exact .inr (toGF_inj.1 (by rw [h]; rfl))
  -- At most one square root has a given parity.
  have huniq : ∀ a b, a < c.p → b < c.p → (a : ZMod c.p) ^ 2 = (b : ZMod c.p) ^ 2 →
      a % 2 = b % 2 → a = b := by
    intro a b ha hb h hpar
    rcases hpm _ _ h with h | h
    · have := congrArg ZMod.val h
      rwa [hval a ha, hval b hb] at this
    · have h0 : toGF ((a + b : Nat) : ZMod c.p) = 0 := by
        have := congrArg toGF h
        simp only [toGF_natCast] at this ⊢
        rw [Lean.Grind.Semiring.natCast_add, this]
        show -(b : Spec.PrimeField.GF c.p) + b = 0
        grind
      rw [Spec.PrimeField.GF.eq_zero_iff] at h0
      have h0 : (a + b) % c.p = 0 := h0
      have h2 := hp.2 2
      rcases Nat.lt_or_ge (a + b) c.p with hab | hab
      · rw [Nat.mod_eq_of_lt hab] at h0; omega
      · have : a + b = c.p := by
          have hm := Nat.mod_eq_sub_mod hab
          rw [Nat.mod_eq_of_lt (by omega : a + b - c.p < c.p)] at hm
          omega
        have h2p : c.p % 2 = 0 := by omega
        have : 2 ∣ c.p := Nat.dvd_of_mod_eq_zero h2p
        rcases h2 this with h2 | h2 <;> omega
  -- `squareRoot?` is `some β` for a square root `β` of the parity `parity`, else `none`.
  have hsome : ∀ β : ZMod c.p, β ^ 2 = α → β.val % 2 = parity →
      squareRoot? c α parity = some β := by
    intro β hβ hpar
    unfold squareRoot?
    have hex : ∃ n ∈ List.range c.p, ((n : ZMod c.p) ^ 2 == α && n % 2 == parity) = true :=
      ⟨β.val, List.mem_range.2 (hlt β), by simp [hcast, hβ, hpar]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hm)
    have hgood := List.find?_some hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hgood
    rw [hm, Option.map_some]
    have := huniq m β.val hmem (hlt β) (by rw [hcast, hgood.1, hβ]) (by rw [hgood.2, hpar])
    rw [this, hcast]
  have hnone : (∀ n, n < c.p → (n : ZMod c.p) ^ 2 = α → n % 2 ≠ parity) →
      squareRoot? c α parity = none := by
    intro h
    unfold squareRoot?
    rw [List.find?_eq_none.2, Option.map_none]
    intro n hn
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    exact h n (List.mem_range.1 hn)
  unfold squareRootFast
  generalize tonelliShanks c.p α = β
  dsimp only
  split
  · rename_i hβ
    split
    · exact hsome β hβ (by assumption)
    · split
      · exact hsome (-β) (by rw [← hβ]; grind) (by assumption)
      · apply hnone
        intro n hn hn2 hpar
        rcases hpm (n : ZMod c.p) β (by rw [hn2, hβ]) with h | h
        · have := congrArg ZMod.val h; rw [hval n hn] at this; subst this; contradiction
        · have := congrArg ZMod.val h; rw [hval n hn] at this; subst this; contradiction
  · split
    · rename_i _ h
      obtain ⟨hα0, hαe⟩ := h
      apply hnone
      intro n hn hn2 _
      apply hαe
      have hn0 : toGF (n : ZMod c.p) ≠ 0 := by
        intro h0
        apply hα0
        rw [← hn2]
        apply toGF_inj.1
        rw [toGF_pow, h0]
        exact Spec.PrimeField.zero_pow' 1
      rw [← hn2]
      apply toGF_inj.1
      rw [toGF_pow, toGF_pow, ← Spec.PrimeField.pow_mul']
      rcases Nat.mod_two_eq_zero_or_one c.p with h2 | h2
      · -- `p = 2`, where `(p - 1) / 2 = 0`
        rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h | h
        · omega
        · rw [show (c.p - 1) / 2 = 0 by omega, Nat.mul_zero, Lean.Grind.Semiring.pow_zero]
          rfl
      · rw [show 2 * ((c.p - 1) / 2) = c.p - 1 by omega]
        exact Spec.PrimeField.GF.pow_p_sub_one _ hn0
    · rfl

/-! ## Examples -/

-- The forms of `p` in SP 800-186, `a = −3`, and `G` on the curve.
example : p256.p = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 ∧ p256.a = -3
    ∧ onCurve p256 p256.G = true ∧ p256.fieldBytes = 32 := by
  decide +kernel

example : p384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 ∧ p384.a = -3
    ∧ onCurve p384 p384.G = true ∧ p384.fieldBytes = 48 := by
  decide +kernel

-- The forms of `p` in SP 800-186 and SEC 2, `a = −3` on P-224, P-521 and the brainpool `t1`
-- curves, and the field lengths of 239 and 521 bits.
example : p224.p = 2 ^ 224 - 2 ^ 96 + 1 ∧ p521.p = 2 ^ 521 - 1
    ∧ secp224k1.p = 2 ^ 224 - 2 ^ 32 - 6803 ∧ secp256k1.p = 2 ^ 256 - 2 ^ 32 - 977
    ∧ p224.a = -3 ∧ p521.a = -3 ∧ brainpoolP256t1.a = -3 ∧ brainpoolP512t1.a = -3
    ∧ prime239v1.fieldBytes = 30 ∧ p521.fieldBytes = 66 := by
  decide +kernel

-- `G` is on each curve whose order has fewer than 224 bits.
example : onCurve secp112r1 secp112r1.G = true
    ∧ onCurve secp112r2 secp112r2.G = true
    ∧ onCurve secp128r1 secp128r1.G = true
    ∧ onCurve secp128r2 secp128r2.G = true
    ∧ onCurve secp160k1 secp160k1.G = true
    ∧ onCurve secp160r1 secp160r1.G = true
    ∧ onCurve secp160r2 secp160r2.G = true
    ∧ onCurve secp192k1 secp192k1.G = true
    ∧ onCurve p192 p192.G = true
    ∧ onCurve prime192v2 prime192v2.G = true
    ∧ onCurve prime192v3 prime192v3.G = true
    ∧ onCurve brainpoolP160r1 brainpoolP160r1.G = true
    ∧ onCurve brainpoolP160t1 brainpoolP160t1.G = true
    ∧ onCurve brainpoolP192r1 brainpoolP192r1.G = true
    ∧ onCurve brainpoolP192t1 brainpoolP192t1.G = true
    ∧ onCurve wtls8 wtls8.G = true
    ∧ onCurve wtls9 wtls9.G = true := by
  decide +kernel

example : onCurve toyCurve toyCurve.G = true ∧ onCurve toyCurve (.some 5 2) = false
    ∧ onCurve toyCurve 0 = false := by
  decide

-- The rules on `toyCurve`: `2G = (6, 3)`, `G + 2G = (10, 6)`, `G + (−G) = O`, `O + G = G`.
example : toyCurve.G + toyCurve.G = .some 6 3 ∧ toyCurve.G + .some 6 3 = .some 10 6
    ∧ toyCurve.G + .some 5 16 = 0 ∧ 0 + toyCurve.G = toyCurve.G := by
  decide +kernel

example : 19 • toyCurve.G = 0 ∧ 18 • toyCurve.G = .some 5 16 ∧ (2 • toyCurve.G).x = some 6
    ∧ (0 : Point toyCurve).x = none := by
  decide +kernel

example : encodePublicKey toyCurve toyCurve.G = some [0x04, 0x05, 0x01]
    ∧ encodePublicKey toyCurve 0 = none := by
  decide +kernel

-- `(22, 1)`, on the curve modulo `17` but out of range, the compressed forms `02 ‖ X` and
-- `03 ‖ X`, `O`'s `00`, and a wrong length.
example : decodePublicKey toyCurve [0x04, 0x05, 0x01] = some toyCurve.G
    ∧ decodePublicKey toyCurve [0x04, 0x16, 0x01] = none
    ∧ decodePublicKey toyCurve [0x02, 0x05] = none ∧ decodePublicKey toyCurve [0x03, 0x05] = none
    ∧ decodePublicKey toyCurve [0x00] = none
    ∧ decodePublicKey toyCurve [0x04, 0x05, 0x01, 0x00] = none := by
  decide +kernel

end Spec.Ecdsa
