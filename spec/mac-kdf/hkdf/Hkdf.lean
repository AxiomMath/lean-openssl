module

public import Hmac
public import Notation
public import CeilDivTheorems

/-!
# HKDF

Sources: [RFC 5869](https://www.rfc-editor.org/rfc/rfc5869):
- Section `Extract`: [§2.2](https://www.rfc-editor.org/rfc/rfc5869#section-2.2)
- Section `Expand`: [§2.3](https://www.rfc-editor.org/rfc/rfc5869#section-2.3). `expand` takes a
  `PRK` of `HashLen` octets, as `extract` gives it; §2.3 allows at least `HashLen` octets.
-/

namespace Spec.Hkdf

open Spec.Notation
open Spec.Hmac (hmac)

/-! ## Extract -/

public abbrev HashLen (H : HashFunction) : Nat := H.L

/-- Extract a fixed-length pseudorandom key from the input keying material using the salt. -/
public def extract (H : HashFunction) (salt IKM : List UInt8) : H.Digest :=
  hmac H salt IKM

/-! ## Expand -/

/-- The first `L` octets of `T(1) ‖ … ‖ T(N)`. -/
public def expand (H : HashFunction) (PRK : H.Digest) (info : List UInt8) (L : Nat)
    (_hL : L ≤ 255 * HashLen H) : Vector UInt8 L :=
  let N := ⌈L / HashLen H⌉
  ((Vector.ofFn fun i : Fin N => T (i + 1)).flatten.take L).cast
    (Nat.min_eq_left (Spec.le_ceilDiv_mul L _ H.L_pos))
where
  /-- The empty initial block and each successive block of RFC 5869 §2.3. -/
  T : (n : Nat) → Vector UInt8 (if n = 0 then 0 else HashLen H)
    | 0 => #v[]
    | n + 1 => hmac H PRK.toList ((T n).toList ‖ info ‖ [UInt8.ofNat (n + 1)])

end Spec.Hkdf
