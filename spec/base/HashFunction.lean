module

/-!
# Hash functions

Sources:
- `HashFunction`, `HashFunction.Digest`: [FIPS 198-1 §2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf#page=9),
  the hash function `H` with input block size `B` and output size `L`, in bytes
-/

namespace Spec

/-- A hash function on byte strings, with an input block of `B` bytes and an output of `L`
bytes. -/
public structure HashFunction where
  B : Nat
  L : Nat
  hash : List UInt8 → Vector UInt8 L
  L_pos : 0 < L
  /-- HMAC appends `B - L` zeros to a hashed key (FIPS 198-1 §4, step 2). -/
  L_le_B : L ≤ B

/-- An output of `H`. -/
public abbrev HashFunction.Digest (H : HashFunction) : Type := Vector UInt8 H.L

end Spec
