module

public import CertChain
import all Init.Data.String.Defs
import all Init.Data.List.SplitOn.Basic
import X509Theorems
import all MlDsa
import all Dsa
import all SlhDsa
import all Calendar
import all CertChain
import all Extensions
import all PathBuilding
import all OpenSslOidRegistry
import all OpenSslOidTable
import all NameComparison
import all GeneralNames
import all Algorithms.Hashes
import all Algorithms.Signatures
import all Algorithms.Keys
import all PssParameters
import all PublicKey
import all Signature
import all EcParameters
import all NameConstr
import all Resources
import all X509
import all Asn1
import all Asn1Time
import all Block
import all Byte
import all CeilDiv
import all EcCurve
import all PrimeCurves
import all Ecdsa
import all Endian
import all Hmac
import all IntegerEncoding
import all Notation
import all RsaVerify
import all Sha1
import all Sha2
import all X509Theorems

/-!
# Certification path validation: theorems and examples for `CertChain.lean`

Sources:
- Examples: [Appendix C.1](https://www.rfc-editor.org/rfc/rfc5280#appendix-C.1) and
  [Appendix C.4](https://www.rfc-editor.org/rfc/rfc5280#appendix-C.4)
-/

namespace Spec.CertChain

open Spec.X509 (Certificate SubjectPublicKeyInfo namesMatch)
open Spec.Keys (certificateSignedByWith)

/-! ## Theorems -/

private theorem runBind (action : StateM σ α) (next : α → StateM σ β) (state : σ) :
    ((action >>= next).run state) = (next (action.run state).1).run (action.run state).2 := rfl

/-- The path that `buildPath` builds starts with the end-entity certificate and ends with a
trust anchor, and the issuer of each certificate is the subject of the next one. -/
public theorem buildPath_eq_some {now : Spec.Calendar.DateTime} {anchors sent : List Certificate} {endEntity : Certificate}
    {chain : List Certificate} (h : buildPath now anchors sent endEntity = some chain) :
    chain.head? = some endEntity ∧
      (∀ c issuer, [c, issuer] <:+: chain →
        namesMatch issuer.tbsCertificate.subject c.tbsCertificate.issuer) ∧
      ∃ a ∈ anchors, chain.getLast? = some a := by
  let R (x y : Certificate) : Prop := namesMatch x.tbsCertificate.subject y.tbsCertificate.issuer
  have best (eligible : Certificate → Bool) (P : Certificate → Prop) :
      ∀ candidates best keys d,
        (∀ entry ∈ candidates, eligible entry.2 → P entry.2) →
        (∀ b ∈ best, P b) →
        ((bestIssuer now eligible candidates best).run keys).1 = some d → P d := by
    intro candidates
    induction candidates with
    | nil => intro b _ d _ hb h; exact hb d h
    | cons entry rest ih =>
      rintro b keys d hc hb h
      obtain ⟨copy, x⟩ := entry
      simp only [bestIssuer, runBind] at h
      have tail := fun e he => hc e (List.mem_cons_of_mem _ he)
      split at h
      · exact ih _ _ _ tail hb h
      rename_i hx
      have px := hc (copy, x) (by simp) (by simpa using hx)
      split at h
      · cases h; exact px
      · apply ih _ _ _ tail _ h
        split
        · simpa using px
        · exact hb
  have subject {a c : Certificate} (h : likelyIssued a c) : R a c := by
    simp only [likelyIssued, Bool.and_eq_true] at h
    exact h.1.1.1
  let P (l : List Certificate) : Prop := ∀ x y, [x, y] <:+: l → R x y
  have cons : ∀ a top below, P (top :: below) → R a top → P (a :: top :: below) := by
    intro a top below hl ha x y hxy
    rcases List.infix_cons_iff.1 hxy with hp | hi
    · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ha
    · exact hl x y hi
  have ext : ∀ fuel (l : List Certificate) trusted keys r,
      ((extend now anchors sent fuel l trusted).run keys).1 = some r →
      (∃ pre, r = pre ++ l) ∧ (P l → P r) ∧ ∃ a ∈ anchors, r.head? = some a := by
    intro fuel
    induction fuel with
    | zero => intro l t k r h; simp [extend] at h
    | succ fuel ih =>
      rintro (_ | ⟨top, below⟩) t keys r h
      · simp [extend] at h
      have step {d trusted keys} (hd : R d top)
          (hr : ((extend now anchors sent fuel (d :: top :: below) trusted).run keys).1 = some r) :
          (∃ pre, r = pre ++ top :: below) ∧ (P (top :: below) → P r) ∧
          ∃ a ∈ anchors, r.head? = some a := by
        obtain ⟨⟨pre, rfl⟩, hc, ha⟩ := ih _ _ _ _ hr
        exact ⟨⟨pre ++ [d], by simp⟩, fun hl => hc (cons _ _ _ hl hd), ha⟩
      simp only [extend] at h
      split at h
      · cases h
      simp only [runBind] at h
      split at h
      · rename_i a ha
        have good : a ∈ anchors ∧ R a top := by
          apply best _ _ _ none _ a _ (by simp) ha
          rintro entry he heq
          simp only [List.mem_map, List.mem_filter] at he
          obtain ⟨d, hd, rfl⟩ := he
          exact ⟨hd.1, subject heq⟩
        split at h
        · split at h
          · rename_i heq
            cases h; exact ⟨⟨[], rfl⟩, id, a, good.1, by simp [heq]⟩
          · cases h
        · split at h
          · cases h; exact ⟨⟨[a], rfl⟩, fun hl => cons _ _ _ hl good.2, a, good.1, rfl⟩
          · exact step good.2 h
      · split at h
        · cases h
        simp only [runBind] at h
        split at h
        · rename_i d hd
          apply step (d := d) _ h
          apply best _ _ _ none _ d _ (by simp) hd
          intro entry _ he
          simp only [Bool.and_eq_true] at he
          exact subject he.2
        · cases h
  change (Option.map List.reverse ((extend now anchors sent (maxDepth + 2) [endEntity] false).run
    ((recordRead .endEntity endEntity).run []).2).1) = some chain at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨pre, rfl⟩, hc, a, ha, hh⟩ := ext _ _ _ _ _ hr
  refine ⟨by simp, ?_, a, ha, by rw [List.getLast?_reverse]; exact hh⟩
  have hP := hc (fun x y hxy => absurd (List.IsInfix.length_le hxy) (by simp))
  intro c issuer hci
  exact hP issuer c (by simpa using List.reverse_infix.2 hci)

/-- The draws that fail at once, in `Option`, whose `none` is a loop: for computing paths where
nothing draws. -/
public def noDraws : Draws Option := ⟨fun _ => some none, fun _ => some none, none⟩

theorem signaturesAndTimes_go_none {draws : Draws Option} {now : Spec.Calendar.DateTime} :
    ∀ (l : List (Certificate × Certificate)),
      checkSignaturesAndTimes.go draws now l = some none →
      ∀ p ∈ l, certificateSignedByWith draws.verifyEcdsa
        p.2.tbsCertificate.subjectPublicKeyInfo p.1 = some true ∧
        validityFailure now p.1 = none
  | [], _, p, hp => absurd hp List.not_mem_nil
  | (c, issuer) :: rest, h, p, hp => by
    unfold checkSignaturesAndTimes.go at h
    by_cases ha : c.algorithmsMatch = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : certificateSignedByWith draws.verifyEcdsa
          issuer.tbsCertificate.subjectPublicKeyInfo c with
      | none => simp [hs] at h
      | some valid =>
        cases valid with
        | false => simp [hs] at h
        | true =>
          cases hv : validityFailure now c with
          | some f => simp [hs, hv] at h
          | none =>
            simp [hs, hv] at h
            rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hs, hv⟩
            · exact signaturesAndTimes_go_none rest h p hp
    · simp [ha] at h

/-- In a path that validates, each certificate below the trust anchor is signed by the next
one and within its validity period, and so is the trust anchor. -/
public theorem validatePath_eq_none {draws : Draws Option} {purpose : Bool → Certificate → Bool}
    {application : List Certificate → Option Failure} {now : Spec.Calendar.DateTime}
    {chain : List Certificate} (h : validatePath draws purpose application now chain = some none) :
    (∀ p ∈ issuedBy chain, certificateSignedByWith draws.verifyEcdsa
        p.2.tbsCertificate.subjectPublicKeyInfo p.1 = some true ∧
      validityFailure now p.1 = none) ∧
      ∀ a ∈ chain.getLast?, validityFailure now a = none := by
  unfold validatePath at h
  split at h
  · simp at h
  · cases hc : checkSignaturesAndTimes draws now chain with
    | none => simp [hc] at h
    | some r =>
      cases r with
      | some f => simp [hc] at h
      | none =>
        unfold checkSignaturesAndTimes at hc
        split at hc
        · simp at hc
        · rename_i hlast
          refine ⟨fun p hp => signaturesAndTimes_go_none _ hc p (List.mem_reverse.2 hp),
            fun a ha => ?_⟩
          rw [Option.mem_def] at ha
          simpa [ha] using hlast

/-! ## Examples -/

open Spec.Asn1 (Tlv readTlv encodeOid tagSet tagUtf8 tagPrintable tagTeletex tagIa5
  tagUniversalString tagBmp tagInt tagNull tagOid tagBool booleanOctet sortLex decodeOid BitString
  oidTlv primitive? sequence? explicit? isTagged optionalComponent int? bitString?)
open Spec.X509 (Name AttributeTypeAndValue RelativeDistinguishedName Validity Extension
  TBSCertificate Certificate AlgorithmIdentifier SubjectPublicKeyInfo idCeSubjectAltName
  extensionsDistinct OpenValue)
open Spec.NameConstr (Form GeneralName Subtree)

def cn (t : OpenValue) : AttributeTypeAndValue := ⟨[2, 5, 4, 3], t⟩

def utf8String (s : String) : OpenValue := .primitive tagUtf8 s.toUTF8.toList

def printableString (s : String) : OpenValue := .primitive tagPrintable s.toUTF8.toList

-- Appendix C.1 as its own trust anchor, inside and after its validity.
example :
    (Spec.X509.decode Spec.X509.appendixC1).map (fun c =>
      let validate (now : Spec.Calendar.DateTime) (chain) :=
        validatePath noDraws (fun _ _ => true) (fun _ => none) now chain
      (buildPath ⟨2004, 5, 1, 0, 0, 0⟩ [c] [] c == some [c],
        [validate ⟨2004, 5, 1, 0, 0, 0⟩ [c], validate ⟨2005, 5, 1, 0, 0, 0⟩ [c]])) =
      some (true, [some none, some (some .expired)]) := by
  decide +kernel

-- The forms of a CA, and the checks of the extensions on the path, the end-entity certificate
-- first: an intermediate CA needs `basicConstraints`, the trust anchor does not.
example :
    let named : Name := ⟨[[cn (utf8String "a")]]⟩
    let bc : Extension := ⟨ExtensionId.basicConstraints.oid, true, [0x30, 0x03, 0x01, 0x01, 0xFF]⟩
    let bc0 : Extension :=
      ⟨ExtensionId.basicConstraints.oid, true, [0x30, 0x06, 0x01, 0x01, 0xFF, 0x02, 0x01, 0x00]⟩
    let ku (bits : UInt8) : Extension := ⟨ExtensionId.keyUsage.oid, true, [0x03, 0x02, 0x00, bits]⟩
    let ns : Extension := ⟨ExtensionId.netscapeCertType.oid, false, [0x03, 0x02, 0x00, 0x01]⟩
    let ca (es : List Extension) : Certificate :=
      Certificate.ofParts { Spec.X509.tinyTbs with version := 2, issuer := named, extensions := some es }
        Spec.X509.tinyAlgorithm ⟨0, []⟩
    let check := checkExtensions (fun _ _ => true)
    [caForm (ca [bc]), caForm Spec.X509.tinyCertificate, caForm (ca [ku 0x04]),
        caForm (ca [bc, ku 0x80]), caForm (ca [ns])] =
      [some .basicConstraints, none, some .keyUsage, none, some (.netscape false)] ∧
    [check [Spec.X509.tinyCertificate, ca [ku 0x04]],
        check [Spec.X509.tinyCertificate, ca [ku 0x04], ca [bc]],
        check [Spec.X509.tinyCertificate, ca [bc], ca [bc], ca [bc0]],
        check [Spec.X509.tinyCertificate, ca [bc0]],
        check [ca [bc, ⟨[1, 2, 3, 4], true, [0x05, 0x00]⟩]],
        check [ca [bc, ⟨[2, 5, 29, 32], true, [0x30, 0x00]⟩]],
        check [Spec.X509.tinyCertificate, { ca [bc] with tbsCertificate.version := 0 }]] =
      [none, some .notCa, some .notCa, none, some .extension, none, none] := by
  decide +kernel

-- An x400Address subtree, and no subtrees.
example :
    let x400 : List UInt8 := [0x30, 0x06, 0xA0, 0x04, 0x30, 0x02, 0xA3, 0x00]
    nameConstraints? x400 =
      some [{ form := .x400Address, excluded := false, value := [], minimumOrMaximum := false }] ∧
    nameConstraints? [0x30, 0x02, 0xA0, 0x00] = some [] := by
  decide +kernel

-- OpenSSL accepts an empty `subjectAltName`, and a dNSName with an octet above 0x7F.
example :
    subjectAltName? [0x30, 0x00] = some [] ∧
      subjectAltName? [0x30, 0x03, 0x82, 0x01, 0xE9] = some [{ form := .dns, value := [0xE9] }] := by
  decide +kernel

-- OpenSSL does not read the components of an x400Address, nor of a SEQUENCE or a constructed `[5]`
-- in an `otherName`; a BIT STRING there with 8 unused bits fails, unless it is in the `[5]`.
example :
    subjectAltName? [0x30, 0x04, 0xA3, 0x02, 0xFF, 0xFF] =
        some [{ form := .x400Address, value := [] }] ∧
      subjectAltName? [0x30, 0x0D, 0xA0, 0x0B, 0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x04, 0x30, 0x02,
        0xFF, 0xFF] = some [{ form := .other, value := [0x2A, 0x03, 0x04] }] ∧
      subjectAltName? [0x30, 0x0D, 0xA0, 0x0B, 0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x04, 0xA5, 0x02,
        0xFF, 0xFF] = some [{ form := .other, value := [0x2A, 0x03, 0x04] }] ∧
      subjectAltName? [0x30, 0x0E, 0xA0, 0x0C, 0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x05, 0xA5, 0x03,
        0x03, 0x01, 0x08] = some [{ form := .other, value := [0x2A, 0x03, 0x04] }] ∧
      subjectAltName? [0x30, 0x0C, 0xA0, 0x0A, 0x06, 0x03, 0x2A, 0x03, 0x04, 0xA0, 0x03, 0x03, 0x01,
        0x08] = none := by
  decide +kernel

-- A subjectAltName of the indefinite form ends at the end-of-contents after its last name, also
-- after an `otherName` of the indefinite form whose `[0]` holds `00 00`; without it, it fails.
example :
    let names := [0x30, 0x80, 0x82, 0x05] ++ "x.com".toUTF8.toList ++
      [0xA0, 0x80, 0x06, 0x01, 0x01, 0xA0, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    subjectAltName? (names ++ [0x00, 0x00]) =
        some [{ form := .dns, value := "x.com".toUTF8.toList }, { form := .other, value := [0x01] }] ∧
      subjectAltName? names = none := by
  decide +kernel

-- So does a `GeneralNames` of the indefinite form further down, here an `authorityCertIssuer`, and
-- each value of the indefinite form around it.
example :
    let issuer := [0xA1, 0x80, 0xA0, 0x80, 0x06, 0x01, 0x01, 0xA0, 0x80, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00]
    (authorityKeyIdentifier? ([0x30, 0x80] ++ issuer ++ [0x00, 0x00])).map (·.authorityCertIssuer) =
      some (some [{ form := .other, value := [0x01] }]) := by
  decide +kernel

-- The host of a URI name, with the deviations of OpenSSL.
example :
    uriHost "http://user@host.example.com:8080/a?b".toUTF8.toList =
        some "host.example.com".toUTF8.toList ∧
      uriHost "urn:example:a".toUTF8.toList = none ∧
      uriHost "http://192.0.2.1/".toUTF8.toList = some "192.0.2.1".toUTF8.toList ∧
      uriHost "http://[2001:db8::1]:443/".toUTF8.toList = some "[2001:db8::1]".toUTF8.toList ∧
      uriHost "http://[2001:db8::1/".toUTF8.toList = none ∧
      uriHost "http:///a".toUTF8.toList = some [] ∧
      uriHost "http://a@b@c/".toUTF8.toList = some "b@c".toUTF8.toList ∧
      uriHost "http://host:/".toUTF8.toList = none ∧
      uriHost "http://host:65536/".toUTF8.toList = none ∧
      uriHost ("http://a.example".toUTF8.toList ++ [0] ++ ".evil".toUTF8.toList) =
        some "a.example".toUTF8.toList := by
  decide +kernel

end Spec.CertChain
