module

public import Algorithms.Signatures
public import X509

/-!
# The parameters of RSASSA-PSS, and NULL parameters

Sources:
- `PssParameters`, `pssParameters?`: `RSASSA-PSS-params` of
  [RFC 4055 §3.1](https://www.rfc-editor.org/rfc/rfc4055#section-3.1) and
  [RFC 8017 Appendix A.2.3](https://www.rfc-editor.org/rfc/rfc8017#appendix-A.2.3), with the hash
  functions of spec/algorithms
- `keyMayRestrictTo`: the key of [RFC 4055 §1.2](https://www.rfc-editor.org/rfc/rfc4055#section-1.2)
-/

namespace Spec.Keys

open Spec.Algorithms (HashAlgorithm)
open Spec.Asn1 (Tlv isTagged optionalComponent int? readBer berSequence? berExplicit?)
open Spec.X509 (AlgorithmIdentifier OpenValue)

/-- The hash functions that the parameters of a key may restrict its signatures to. -/
-- RFC 4055 §3.1 permits SHA-1, SHA-224, SHA-256, SHA-384 and SHA-512.
-- OpenSSL also accepts SHA-512/224 and SHA-512/256 as restrictions.
public def keyMayRestrictTo : HashAlgorithm → Bool
  | .digest d => d ∉ [.sha3_224, .sha3_256, .sha3_384, .sha3_512]
  | _ => false

/-- The parameters of RSASSA-PSS: the hash function, MGF1's hash function, the salt length and
the trailer field. -/
public structure PssParameters where
  hash : HashAlgorithm
  mgfHash : HashAlgorithm
  saltLength : Int
  trailerField : Int
  deriving @[expose] DecidableEq

/-- The parameters of a signature: a salt length of 0 or more, and the trailer field 1. -/
public def PssParameters.valid (p : PssParameters) : Bool := 0 ≤ p.saltLength && p.trailerField == 1

/-- `id-mgf1`. -/
def idMgf1 : List Nat := Spec.Algorithms.pkcs1 8

/-- A hash function's `AlgorithmIdentifier`. -/
-- OpenSSL deviates from RFC 4055 §2.1 (the parameters are absent or NULL): it ignores them.
def pssHash? (t : Tlv) : Option HashAlgorithm :=
  (AlgorithmIdentifier.ofTlv? t).bind (HashAlgorithm.ofOid? ·.algorithm)

/-- The value inside the `[n] EXPLICIT` of an optional component, read by `read`, or `default`. -/
def explicitOr {α : Type} (n : Nat) (default : α) (read : Tlv → Option α) : Option Tlv → Option α
  | some t => (berExplicit? n t).bind (read ·.1)
  | none => some default

/-- `RSASSA-PSS-params`, with its DEFAULTs: SHA-1, MGF1 with SHA-1, 20 octets of salt, and the
trailer field 1. Neither the salt length nor the trailer field is checked here. -/
-- OpenSSL deviates from RFC 4055 §3.1 (DER): it reads the parameters as BER, and it does not read
-- the parameters of the hash functions' `AlgorithmIdentifier`s, which need not be well formed (an
-- ANY of type SEQUENCE keeps its octets).
public def pssParameters? (parameters : Option OpenValue) : Option PssParameters := do
  let read : OpenValue → Option Tlv := fun
    | .encoded octets => (readBer octets).map (·.1)
    | .primitive tagNumber contents => some (Tlv.primitive tagNumber contents)
  let components ← ((parameters.bind read).bind berSequence?).map (·.map (·.1))
  let (hash, components) := optionalComponent (isTagged 0) components
  let (mask, components) := optionalComponent (isTagged 1) components
  let (salt, components) := optionalComponent (isTagged 2) components
  let (trailer, components) := optionalComponent (isTagged 3) components
  if components ≠ [] then none
  let mgf1 (t : Tlv) : Option HashAlgorithm := (AlgorithmIdentifier.ofTlv? t).bind fun m =>
    if m.algorithm = idMgf1 then (m.parameters.bind read).bind pssHash? else none
  some ⟨← explicitOr 0 (.digest .sha1) pssHash? hash, ← explicitOr 1 (.digest .sha1) mgf1 mask,
    ← explicitOr 2 20 int? salt, ← explicitOr 3 1 int? trailer⟩

end Spec.Keys
