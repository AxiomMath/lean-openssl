module

public import Block
public import Notation
public import Sha1
public import Sha2
import all HashFunction

/-!
# HMAC

Sources:
- `ipad`, `opad`, `K₀`, `hmac`: [RFC 2104 §2](https://www.rfc-editor.org/rfc/rfc2104#section-2).
- `ipad`, `opad`: [FIPS 198-1 §2.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf#page=9).
- `K₀`: [FIPS 198-1 §4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf#page=10), Table 1, steps 1–3.
- `hmac`: [FIPS 198-1 §4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf#page=10), Table 1, steps 4–9.
-/

namespace Spec.Hmac

open Spec.Notation

def ipad (B : Nat) : Vector UInt8 B := Vector.replicate B 0x36

def opad (B : Nat) : Vector UInt8 B := Vector.replicate B 0x5c

/-- Step 2 for a key longer than `B` bytes, steps 1 and 3 for the others. -/
def K₀ (H : HashFunction) (K : List UInt8) : Vector UInt8 H.B :=
  if h : K.length > H.B then
    (H.hash K ‖ Vector.replicate (H.B - H.L) (0 : UInt8)).cast (by have := H.L_le_B; omega)
  else
    ⟨(K ‖ List.replicate (H.B - K.length) 0).toArray, by simp at h ⊢; omega⟩

/-- Authenticate `text` with key `K` by hashing with the inner and outer pads. -/
public def hmac (H : HashFunction) (K text : List UInt8) : H.Digest :=
  H.hash ((K₀ H K ⊕ opad H.B).toList ‖ (H.hash ((K₀ H K ⊕ ipad H.B).toList ‖ text)).toList)

end Spec.Hmac
