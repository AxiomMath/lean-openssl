module

public import Curve25519Theorems
public import EndianTheorems
import all Curve25519

/-!
# X25519

Sources: [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748#section-5), with `bits = 255`:
- `decodeLittleEndian`, `decodeUCoordinate`, `encodeUCoordinate`: the Python functions
- `clamp`, `decodeScalar25519`: `decodeScalar25519` in Python
- `a24`, `cswap`, `LadderState`, `ladderStep`, `montgomeryLadder`, `X25519`: the procedure of
  [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748#section-5) and the text around it.
  `swap ^= k_t` is exclusive or
  ([erratum 7625](https://www.rfc-editor.org/errata/eid7625)).
- `basePointU`, `publicKey`, `sharedSecret`, `isAllZero`:
  [RFC 7748 §6.1](https://www.rfc-editor.org/rfc/rfc7748#section-6.1), with the base point of
  [§4.1](https://www.rfc-editor.org/rfc/rfc7748#section-4.1)
-/

namespace Spec.X25519

open Spec.Curve25519
open Spec.Endian

public def bits : Nat := 255

public def decodeLittleEndian (b : Vector UInt8 32) : Nat := leValue b.toList

/-- The low `bits` bits, and the cast reduces the non-canonical values modulo `p`. -/
public def decodeUCoordinate (u : Vector UInt8 32) : FieldElement :=
  ((decodeLittleEndian u % 2 ^ bits : Nat) : FieldElement)

/-- `u % p` is the residue `u.val`. -/
public def encodeUCoordinate (u : FieldElement) : Vector UInt8 32 :=
  ⟨(leFixedBytes 32 ⟨u.val, Nat.lt_trans u.val_lt (by decide)⟩).toArray,
    by rw [List.size_toArray, length_leFixedBytes]⟩

/-- The first three lines of `decodeScalar25519`. -/
public def clamp (k : Vector UInt8 32) : Vector UInt8 32 :=
  let k := k.set 0 (k[0] &&& 248)
  let k := k.set 31 (k[31] &&& 127)
  k.set 31 (k[31] ||| 64)

public def decodeScalar25519 (k : Vector UInt8 32) : Nat := decodeLittleEndian (clamp k)

public def a24 : FieldElement := 121665

/-- The pair, swapped when `swap` is `1`. -/
def cswap (swap : Bool) (x_2 x_3 : FieldElement) : FieldElement × FieldElement :=
  if swap then (x_3, x_2) else (x_2, x_3)

/-- The variables of the procedure, with `swap` as `true` for `1`. -/
public structure LadderState where
  x_2 : FieldElement
  z_2 : FieldElement
  x_3 : FieldElement
  z_3 : FieldElement
  swap : Bool

/-- The body of the loop at `t`, with `x_1 = u` and `k_t = (k >> t) & 1` as `k.testBit t`. -/
public def ladderStep (k : Nat) (x_1 : FieldElement) (s : LadderState) (t : Nat) : LadderState :=
  let k_t := k.testBit t
  let swap := s.swap ^^ k_t
  let (x_2, x_3) := cswap swap s.x_2 s.x_3
  let (z_2, z_3) := cswap swap s.z_2 s.z_3
  let swap := k_t
  let A := x_2 + z_2
  let AA := A ^ 2
  let B := x_2 - z_2
  let BB := B ^ 2
  let E := AA - BB
  let C := x_3 + z_3
  let D := x_3 - z_3
  let DA := D * A
  let CB := C * B
  { x_3 := (DA + CB) ^ 2
    z_3 := x_1 * (DA - CB) ^ 2
    x_2 := AA * BB
    z_2 := E * (AA + a24 * E)
    swap }

public def montgomeryLadder (k : Nat) (u : FieldElement) : FieldElement :=
  let x_1 := u
  let s := (List.range bits).reverse.foldl (ladderStep k x_1)
    { x_2 := 1, z_2 := 0, x_3 := u, z_3 := 1, swap := false }
  let (x_2, _) := cswap s.swap s.x_2 s.x_3
  let (z_2, _) := cswap s.swap s.z_2 s.z_3
  x_2 * z_2 ^ (p - 2)

public def X25519 (k u : Vector UInt8 32) : Vector UInt8 32 :=
  encodeUCoordinate (montgomeryLadder (decodeScalar25519 k) (decodeUCoordinate u))

/-- `9`, the u-coordinate of the base point, encoded. -/
def basePointU : Vector UInt8 32 := encodeUCoordinate Montgomery.basePoint.1

/-- `K_A = X25519(a, 9)`. -/
public def publicKey (a : Vector UInt8 32) : Vector UInt8 32 := X25519 a basePointU

/-- `K = X25519(a, K_B)`, from the own private key `a` and the other side's public key `K_B`. -/
public def sharedSecret (a K_B : Vector UInt8 32) : Vector UInt8 32 := X25519 a K_B

public def isAllZero (K : Vector UInt8 32) : Bool := K == Vector.replicate 32 0

end Spec.X25519
