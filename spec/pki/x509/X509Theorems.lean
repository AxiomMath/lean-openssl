module

public import X509
public import Asn1Theorems
public import BerTheorems
public import Asn1TimeTheorems
import all Asn1
import all Ber
import all Asn1Time
import all Calendar
import all X509
import all Byte
import all Endian

/-!
# X.509 certificates: theorems and examples for `X509.lean`
-/

namespace Spec.X509

open Spec.Asn1 (Tlv maxLengthOctets oidArcsOk readTlv primitive? isTagged optionalComponent intTlv
  int? BitString hasLength_of_mem primitive?_primitive oid?_oidTlv int?_intTlv mapM_map_eq_some
  Readable readBer_encode berSequence?_sequence berSequenceOf?_sequence berSetOf?_setOf
  berExplicit?_explicit berString?_primitive readTlv_eq_some_iff)
open Spec.Asn1Time (TimeType format)

/-- The tag of a TLV that the encoders write is below `tagNumberBound`, and it is not the
end-of-contents octets. -/
local macro "tags" : tactic => `(tactic| simp [Spec.Asn1.tagNumberBound, Spec.Asn1.oidTlv,
  Tlv.primitive, Tlv.sequence, Tlv.setOf, Tlv.ofComponents, Tlv.explicit, intTlv,
  AlgorithmIdentifier.toTlv, BitString.toTlv, BitString.implicit, Time.toTlv, Extension.toTlv,
  TBSCertificate.toTlv, Name.toTlv, Validity.toTlv, SubjectPublicKeyInfo.toTlv, extensionsToTlv,
  AttributeTypeAndValue.toTlv, rdnToTlv, show Spec.Asn1.tagOid = 6 from rfl,
  show Spec.Asn1.tagSequence = 16 from rfl, show Spec.Asn1.tagSet = 17 from rfl,
  show Spec.Asn1.tagInt = 2 from rfl, show Spec.Asn1.tagBool = 1 from rfl,
  show Spec.Asn1.tagOctetString = 4 from rfl, TimeType.tag, show Spec.Asn1Time.tagUtcTime = 23 from rfl,
  show Spec.Asn1Time.tagGeneralizedTime = 24 from rfl, show Spec.Asn1.tagBitString = 3 from rfl])

/-! ## Theorems -/

/-! ### The parts of a certificate -/

/-- `Version.ofInt?` reads back a version. -/
public theorem Version.ofInt?_toInt (v : Version) : Version.ofInt? v.toInt = some v := by
  cases v <;> decide

/-- A value that `read` reads back is the encoding of a TLV that `readBer` reads. -/
theorem readsBack_tlv {read : Tlv → List UInt8 → Option OpenValue} {v : OpenValue}
    (h : readsBack read v = true) :
    ∃ t, Readable t ∧ v.encode = t.encode ∧ read t t.encode = some v := by
  simp only [readsBack] at h
  split at h
  · rename_i t ht
    obtain ⟨hl, he⟩ := (readTlv_eq_some_iff _ _ _).mp ht
    simp only [List.append_nil] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact ⟨t, ⟨hl, h.1.1, h.1.2⟩, he, he ▸ h.2⟩
  · simp at h

/-- `AlgorithmIdentifier.ofTlv?` reads back a valid `AlgorithmIdentifier`. -/
public theorem AlgorithmIdentifier.ofTlv?_toTlv (a : AlgorithmIdentifier)
    (hl : a.toTlv.contents.length < UInt8.size ^ maxLengthOctets) (hv : a.valid = true) :
    AlgorithmIdentifier.ofTlv? a.toTlv = some a := by
  rcases a with ⟨alg, params⟩
  simp only [AlgorithmIdentifier.valid, Bool.and_eq_true] at hv
  obtain ⟨hoid, hp⟩ := hv
  cases params with
  | none =>
    have he : AlgorithmIdentifier.toTlv ⟨alg, none⟩ = Tlv.sequence [Spec.Asn1.oidTlv alg] := by
      simp [AlgorithmIdentifier.toTlv, Tlv.sequence, Tlv.ofComponents]
    rw [he] at hl ⊢
    rw [AlgorithmIdentifier.ofTlv?, berSequence?_sequence _ (by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨hasLength_of_mem hl (by simp), by tags, by tags⟩)]
    simp [oid?_oidTlv _ hoid]
  | some v =>
    obtain ⟨t, ht, hve, hr⟩ := readsBack_tlv (by simpa [OpenValue.valid] using hp)
    have he : AlgorithmIdentifier.toTlv ⟨alg, some v⟩ = Tlv.sequence [Spec.Asn1.oidTlv alg, t] := by
      simp [AlgorithmIdentifier.toTlv, Tlv.sequence, Tlv.ofComponents, hve]
    rw [he] at hl ⊢
    rw [AlgorithmIdentifier.ofTlv?, berSequence?_sequence _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨⟨hasLength_of_mem hl (by simp), by tags, by tags⟩,
        ht⟩)]
    simp [oid?_oidTlv _ hoid, hr]

/-- `Name.ofTlv?` reads back a valid `Name`. -/
public theorem Name.ofTlv?_toTlv (n : Name) (hl : n.toTlv.contents.length < UInt8.size ^ maxLengthOctets)
    (hv : n.valid = true) : Name.ofTlv? n.toTlv = some n := by
  have attributeOfTlv : ∀ a : AttributeTypeAndValue,
      a.toTlv.contents.length < UInt8.size ^ maxLengthOctets → oidArcsOk a.type = true →
        readsBack attributeValue? a.value = true →
        AttributeTypeAndValue.ofTlv? a.toTlv = some a := by
    intro a hl hoid hr
    obtain ⟨t, ht, hve, hread⟩ := readsBack_tlv hr
    have he : a.toTlv = Tlv.sequence [Spec.Asn1.oidTlv a.type, t] := by
      simp [AttributeTypeAndValue.toTlv, Tlv.sequence, Tlv.ofComponents, hve]
    rw [he] at hl ⊢
    rw [AttributeTypeAndValue.ofTlv?, berSequence?_sequence _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨⟨hasLength_of_mem hl (by simp), by tags, by tags⟩,
        ht⟩)]
    simp [oid?_oidTlv _ hoid, hread]
  have readable : ∀ (ts : List Tlv) (c : Spec.Asn1.TagClass) (k : Nat),
      (Tlv.ofComponents c k ts).contents.length < UInt8.size ^ maxLengthOctets →
      ∀ t ∈ ts, t.constructed = true → t.tagNumber < Spec.Asn1.tagNumberBound → Readable t := by
    intro ts c k hl t ht hc hn
    refine ⟨hasLength_of_mem hl ht, hn, ?_⟩
    intro h; rw [h] at hc; simp at hc
  have rdn : ∀ r : RelativeDistinguishedName,
      (rdnToTlv r).contents.length < UInt8.size ^ maxLengthOctets →
        r.all (fun a => oidArcsOk a.type && readsBack attributeValue? a.value) = true →
        rdnOfTlv? (rdnToTlv r) = some r := by
    intro r hl hv
    have hm : ∀ t ∈ r.map AttributeTypeAndValue.toTlv, Readable t := by
      intro t ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact readable _ _ _ hl _ ht rfl (by tags)
    rw [rdnToTlv, rdnOfTlv?, berSetOf?_setOf _ hm, Option.bind_some, List.map_map]
    have := mapM_map_eq_some (fun a => ((AttributeTypeAndValue.toTlv a), a.toTlv.encode))
      (fun p => AttributeTypeAndValue.ofTlv? p.1) id r fun a ha => by
        have h := List.all_eq_true.mp hv a ha
        simp only [Bool.and_eq_true] at h
        exact attributeOfTlv a (hasLength_of_mem hl (List.mem_map_of_mem ha)) h.1 h.2
    simpa [Function.comp_def] using this
  rcases n with ⟨rdns⟩
  simp only [Name.toTlv, Name.valid] at hl hv ⊢
  have hm : ∀ t ∈ rdns.map rdnToTlv, Readable t := by
    intro t ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    exact readable _ _ _ hl _ ht rfl (by tags)
  rw [Name.ofTlv?, berSequenceOf?_sequence _ hm, Option.bind_some, List.map_map]
  have := mapM_map_eq_some (fun r => (rdnToTlv r, (rdnToTlv r).encode))
    (fun p => rdnOfTlv? p.1) id rdns fun r hr =>
    rdn r (hasLength_of_mem hl (List.mem_map_of_mem hr)) (by
      have := List.all_eq_true.mp hv r hr
      simp only [rdnValid, Bool.and_eq_true] at this
      exact this.1.2)
  simp only [List.map_id_fun, id_eq] at this
  simp only [Function.comp_def]
  rw [this]
  rfl

/-- `Time.ofTlv?` reads back a valid `Time`. -/
public theorem Time.ofTlv?_toTlv (t : Time) (hv : t.valid = true) : Time.ofTlv? t.toTlv = some t := by
  rcases t with ⟨type, contents⟩
  have hof : TimeType.ofTag type.tag = some type := by cases type <;> decide
  simp only [Time.valid, Time.value?, Option.isSome_iff_exists] at hv
  obtain ⟨value, hp⟩ := hv
  obtain ⟨-, hf⟩ := (Spec.Asn1Time.parse_eq_some_iff type contents value).mp hp
  have hw : ∀ w n, (Spec.Ascii.decimalFixedWidth w n).length = w := by
    intro w; induction w <;> simp [Spec.Ascii.decimalFixedWidth, *]
  subst hf
  have hl : ∀ ty : TimeType, (format ty value).length = ty.yearDigits + 11 := by
    intro ty; simp [format, hw]
  rw [Time.toTlv, Time.ofTlv?]
  cases type <;>
    simp [universalContents?, hl, TimeType.tag, Tlv.primitive,
      show TimeType.ofTag 23 = some .utc from rfl, show TimeType.ofTag 24 = some .generalized from rfl,
      show Spec.Asn1Time.tagUtcTime = 23 from rfl, show Spec.Asn1Time.tagGeneralizedTime = 24 from rfl,
      show Spec.Asn1.tagBitString = 3 from rfl, Spec.Asn1.tagBool, Spec.Asn1.tagInt, tagEnumerated,
      Spec.Asn1.tagNull, Spec.Asn1.tagOid, Spec.Asn1.tagBmp, Spec.Asn1.tagUniversalString] <;>
    exact ⟨by simp [Spec.Asn1.berString?, Spec.Asn1.berStringWith], by decide⟩

/-- `SubjectPublicKeyInfo.ofTlv?` reads back a valid `SubjectPublicKeyInfo`. -/
public theorem SubjectPublicKeyInfo.ofTlv?_toTlv (s : SubjectPublicKeyInfo)
    (hl : s.toTlv.contents.length < UInt8.size ^ maxLengthOctets) (hv : s.valid = true) :
    SubjectPublicKeyInfo.ofTlv? s.toTlv = some s := by
  obtain ⟨a, k, d, e⟩ := s
  simp only [SubjectPublicKeyInfo.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hv, rfl⟩, rfl⟩, -⟩ := hv
  rw [SubjectPublicKeyInfo.toTlv] at hl ⊢
  have hm : ∀ t ∈ [a.toTlv, k.toTlv], Readable t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨hasLength_of_mem hl (by simp), by tags, by tags⟩,
      ⟨hasLength_of_mem hl (by simp), by tags, by tags⟩⟩
  rw [SubjectPublicKeyInfo.ofTlv?, berSequence?_sequence _ hm]
  simp [bitStringOfTlv?,
    BitString.toTlv, berString?_primitive, Spec.Asn1.BitString.ofBer?_contents _ hv.2,
    a.ofTlv?_toTlv (hasLength_of_mem hl (by simp)) hv.1]

/-- `extensionsOfTlv?` reads back valid `Extensions`. -/
public theorem extensionsOfTlv?_extensionsToTlv (es : List Extension)
    (hl : (extensionsToTlv es).contents.length < UInt8.size ^ maxLengthOctets)
    (hv : es.all Extension.valid = true) : extensionsOfTlv? (extensionsToTlv es) = some es := by
  have extension : ∀ e : Extension, e.toTlv.contents.length < UInt8.size ^ maxLengthOctets →
      e.valid = true → Extension.ofTlv? e.toTlv = some e := by
    intro e hl hv
    rcases e with ⟨id, crit, value⟩
    simp only [Extension.valid] at hv
    cases crit <;>
      simp only [Extension.toTlv, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, List.append_nil] at hl ⊢ <;>
      (simp only [Extension.ofTlv?]
       rw [berSequence?_sequence _ fun x hx => ⟨hasLength_of_mem hl hx, by
         simp at hx; rcases hx with rfl | rfl | rfl <;> tags, by
         simp at hx; rcases hx with rfl | rfl | rfl <;> tags⟩]
       simp [oid?_oidTlv _ hv, primitive?_primitive, berString?_primitive, Spec.Asn1.berBoolean,
         Spec.Asn1.booleanOctet])
  have hes : ∀ t ∈ es.map Extension.toTlv, Readable t := by
    intro t ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
    refine ⟨hasLength_of_mem hl ht, by tags, by tags⟩
  rw [extensionsOfTlv?, extensionsToTlv, berSequenceOf?_sequence _ hes, Option.bind_some, List.map_map]
  have := mapM_map_eq_some (fun e => (Extension.toTlv e, e.toTlv.encode))
    (fun p => Extension.ofTlv? p.1) id es fun e he =>
    extension e (hasLength_of_mem hl (List.mem_map_of_mem he)) (List.all_eq_true.mp hv e he)
  simpa [Function.comp_def] using this

/-- `taggedExtensions?` reads back valid `Extensions` under `[n] EXPLICIT`. -/
public theorem taggedExtensions?_taggedExtensions (n : Nat) (es : List Extension)
    (hl : (taggedExtensions n es).contents.length < UInt8.size ^ maxLengthOctets)
    (hv : es.all Extension.valid = true) : taggedExtensions? n (taggedExtensions n es) = some es := by
  have hseq := hasLength_of_mem hl (t := extensionsToTlv es) (by simp)
  rw [taggedExtensions?, taggedExtensions, berExplicit?_explicit _ _
    ⟨hseq, by tags, by tags⟩, Option.bind_some,
    extensionsOfTlv?_extensionsToTlv es hseq hv]

/-- `Certificate.ofTlv?` reads back a valid certificate. -/
public theorem Certificate.ofTlv?_toTlv (c : Certificate) (hv : c.Valid) :
    Certificate.ofTlv? c.toTlv = some c := by
  obtain ⟨hl, htbs, halg, hsig, hoctets, -⟩ := hv
  have hm := fun x hx => hasLength_of_mem hl (t := x) hx
  have tbs : TBSCertificate.ofTlv? c.tbsCertificate.toTlv = some c.tbsCertificate := by
    have hl := hm c.tbsCertificate.toTlv (by simp)
    generalize c.tbsCertificate = t at hl htbs
    have hm : ∀ x ∈ (versionComponent t.version).toList ++ [intTlv t.serialNumber,
        t.signature.toTlv, t.issuer.toTlv, t.validity.toTlv, t.subject.toTlv,
        t.subjectPublicKeyInfo.toTlv] ++ t.optionalTail,
        x.contents.length < UInt8.size ^ maxLengthOctets :=
      fun x hx => hasLength_of_mem hl hx
    have hr : ∀ x ∈ (versionComponent t.version).toList ++ [intTlv t.serialNumber,
        t.signature.toTlv, t.issuer.toTlv, t.validity.toTlv, t.subject.toTlv,
        t.subjectPublicKeyInfo.toTlv] ++ t.optionalTail, Readable x := by
      have hver : ∀ x ∈ (versionComponent t.version).toList,
          x.tagNumber = 0 ∧ x.tagClass = .context := by
        unfold versionComponent; split <;> simp [Tlv.explicit, Tlv.ofComponents]
      have htail : ∀ x ∈ t.optionalTail, x.tagNumber ≤ 3 ∧ x.tagClass = .context := by
        simp only [TBSCertificate.optionalTail]
        cases t.issuerUniqueID <;> cases t.subjectUniqueID <;> cases t.extensions <;>
          simp [BitString.implicit, taggedExtensions, Tlv.explicit, Tlv.ofComponents]
      have context : ∀ x : Tlv, x.tagNumber ≤ 3 → x.tagClass = .context →
          x.tagNumber < Spec.Asn1.tagNumberBound ∧ x ≠ ⟨.universal, false, 0, []⟩ := by
        intro x hn hc
        refine ⟨by simp only [Spec.Asn1.tagNumberBound]; omega, ?_⟩
        intro h; rw [h] at hc; simp at hc
      intro x hx
      refine ⟨hm x hx, ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (h | h) | h
      · obtain ⟨h1, h2⟩ := hver x h; exact context x (by omega) h2
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by tags, by tags⟩
      · obtain ⟨h1, h2⟩ := htail x h; exact context x h1 h2
    simp only [TBSCertificate.valid, Bool.and_eq_true] at htbs
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hsig⟩, hiss⟩, hval⟩, hsub⟩, hspki⟩, hiu⟩, hsu⟩, hexts⟩ := htbs
    have hver : versionOfComponent? (versionComponent t.version) = some t.version := by
      unfold versionComponent
      split
      · rename_i h; simp only [versionOfComponent?, h]
      · have hx := hr (Tlv.explicit 0 (intTlv t.version)) (by simp [versionComponent, *])
        have hi : Readable (intTlv t.version) :=
          ⟨hasLength_of_mem hx.1 (List.mem_singleton_self _), by tags,
            by tags⟩
        simp [versionOfComponent?, berExplicit?_explicit _ _ hi, int?_intTlv]
    have hvalidity : Validity.ofTlv? t.validity.toTlv = some t.validity := by
      have hl := hm t.validity.toTlv (by simp)
      rw [Validity.toTlv] at hl ⊢
      simp only [Validity.valid, Bool.and_eq_true] at hval
      rw [Validity.ofTlv?, berSequence?_sequence _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        have time : ∀ x : Time, x.toTlv.tagNumber < Spec.Asn1.tagNumberBound ∧
            x.toTlv ≠ ⟨.universal, false, 0, []⟩ := by
          intro x; rcases x with ⟨ty, _⟩; cases ty <;> tags
        exact ⟨⟨hasLength_of_mem hl (by simp), time _⟩, ⟨hasLength_of_mem hl (by simp), time _⟩⟩)]
      simp [Time.ofTlv?_toTlv _ hval.1, Time.ofTlv?_toTlv _ hval.2]
    have hex : (t.extensions.map (taggedExtensions 3)).mapM (taggedExtensions? 3) =
        some t.extensions := by
      cases h : t.extensions with
      | none => rfl
      | some es =>
        rw [h] at hexts
        simp only [Option.all_some, extensionsValid, Bool.and_eq_true] at hexts
        simp only [Option.map_some, Option.mapM, Option.map_eq_map]
        rw [taggedExtensions?_taggedExtensions 3 es
          (hm _ (by simp [TBSCertificate.optionalTail, h])) hexts.2]
        rfl
    let received (x : Tlv) := (x, x.encode)
    have hversion (rest : List Tlv) :
        optionalComponent (isTagged 0 ·.1)
          (((versionComponent t.version).toList ++ intTlv t.serialNumber :: rest).map received) =
        ((versionComponent t.version).map received, (intTlv t.serialNumber :: rest).map received) := by
      unfold versionComponent; split <;> rfl
    have htail : optionalComponent (isTagged 1) t.optionalTail =
          (t.issuerUniqueID.map (BitString.implicit 1),
            (t.subjectUniqueID.map (BitString.implicit 2)).toList ++
              (t.extensions.map (taggedExtensions 3)).toList) ∧
        optionalComponent (isTagged 2) ((t.subjectUniqueID.map (BitString.implicit 2)).toList ++
              (t.extensions.map (taggedExtensions 3)).toList) =
          (t.subjectUniqueID.map (BitString.implicit 2),
            (t.extensions.map (taggedExtensions 3)).toList) ∧
        optionalComponent (isTagged 3) (t.extensions.map (taggedExtensions 3)).toList =
          (t.extensions.map (taggedExtensions 3), []) := by
      rcases t with ⟨_, _, _, _, _, _, _, iu, su, ex⟩
      cases iu <;> cases su <;> cases ex <;> exact ⟨rfl, rfl, rfl⟩
    have huid : ∀ (n : Nat) (o : Option BitString), o.all BitString.valid = true →
        (o.map (BitString.implicit n)).mapM (implicitBitString? n) = some o := by
      intro n o ho
      cases o with
      | none => rfl
      | some b =>
        simp only [Option.all_some] at ho
        simp [Option.mapM, implicitBitString?, BitString.implicit, Spec.Asn1.berImplicitString?,
          Spec.Asn1.berStringWith, Spec.Asn1.BitString.ofBer?_contents _ ho]
    obtain ⟨h1, h2, h3⟩ := htail
    have hspki' : SubjectPublicKeyInfo.ofReceived? t.subjectPublicKeyInfo.toTlv
        t.subjectPublicKeyInfo.toTlv.encode = some t.subjectPublicKeyInfo := by
      have hd := hspki
      simp only [SubjectPublicKeyInfo.valid, Bool.and_eq_true] at hd
      simp only [SubjectPublicKeyInfo.ofReceived?,
        t.subjectPublicKeyInfo.ofTlv?_toTlv (hm _ (by simp)) hspki, Option.map_some, beq_self_eq_true,
        hd.2]
      have e : ∀ s : SubjectPublicKeyInfo, s.receivedAsDer = true → s.keyDecodable = true →
          { s with receivedAsDer := true, keyDecodable := true } = s := by
        intro s h1 h2; cases s; simp_all
      rw [e _ hd.1.1.2 hd.1.2]
    rw [TBSCertificate.toTlv, TBSCertificate.ofTlv?, berSequence?_sequence _ hr, Option.bind_some]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hversion]
    simp only [received, List.map_cons, Option.map_map, List.map_map, Function.comp_def,
      Option.map_id', List.map_id']
    simp only [hver, Option.bind_some, h1, h2, h3, ite_true, int?_intTlv,
      t.signature.ofTlv?_toTlv (hm _ (by simp)) hsig, t.issuer.ofTlv?_toTlv (hm _ (by simp)) hiss,
      hvalidity, t.subject.ofTlv?_toTlv (hm _ (by simp)) hsub,
      hspki', huid 1 _ hiu, huid 2 _ hsu, hex]
    rfl
  rw [Certificate.toTlv]
  rw [Certificate.ofTlv?, berSequence?_sequence _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨hm _ (by simp), by tags, by tags⟩,
      ⟨hm _ (by simp), by tags, by tags⟩,
      ⟨hm _ (by simp), by tags, by tags⟩⟩)]
  simp [bitStringOfTlv?, BitString.toTlv, berString?_primitive,
    Spec.Asn1.BitString.ofBer?_contents _ hsig, tbs, ← hoctets,
    c.signatureAlgorithm.ofTlv?_toTlv (hm _ (by simp)) halg]

/-! ### The certificate -/

/-- `decode` reads back a valid certificate from its DER encoding. -/
public theorem decode_encode (c : Certificate) (hv : c.Valid) : decode c.encode = some c := by
  have hr := readBer_encode c.toTlv [] hv.1 (by simp [Certificate.toTlv]; tags)
    (by simp [Certificate.toTlv, Tlv.sequence, Tlv.ofComponents])
  simp only [List.append_nil] at hr
  simp [decode, decodePrefix, Certificate.encode, hr, c.ofTlv?_toTlv hv, hv.2.2.2.2.2]

/-! ## Examples -/

open Spec.Asn1 (Tlv tagBool tagInt tagOctetString oidTlv intTlv BitString)
open Spec.Asn1Time (TimeType format)
open Spec.Calendar (DateTime)

/-- The certificate of Appendix C.1, from its annotated dump. -/
public def appendixC1 : List UInt8 :=
 [0x30, 0x82, 0x02, 0x3E, 0x30, 0x82, 0x01, 0xA7, 0xA0, 0x03, 0x02, 0x01, 0x02, 0x02,
  0x01, 0x11, 0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01,
  0x05, 0x05, 0x00, 0x30, 0x43, 0x31, 0x13, 0x30, 0x11, 0x06, 0x0A, 0x09, 0x92, 0x26,
  0x89, 0x93, 0xF2, 0x2C, 0x64, 0x01, 0x19, 0x16, 0x03, 0x63, 0x6F, 0x6D, 0x31, 0x17,
  0x30, 0x15, 0x06, 0x0A, 0x09, 0x92, 0x26, 0x89, 0x93, 0xF2, 0x2C, 0x64, 0x01, 0x19,
  0x16, 0x07, 0x65, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65, 0x31, 0x13, 0x30, 0x11, 0x06,
  0x03, 0x55, 0x04, 0x03, 0x13, 0x0A, 0x45, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65, 0x20,
  0x43, 0x41, 0x30, 0x1E, 0x17, 0x0D, 0x30, 0x34, 0x30, 0x34, 0x33, 0x30, 0x31, 0x34,
  0x32, 0x35, 0x33, 0x34, 0x5A, 0x17, 0x0D, 0x30, 0x35, 0x30, 0x34, 0x33, 0x30, 0x31,
  0x34, 0x32, 0x35, 0x33, 0x34, 0x5A, 0x30, 0x43, 0x31, 0x13, 0x30, 0x11, 0x06, 0x0A,
  0x09, 0x92, 0x26, 0x89, 0x93, 0xF2, 0x2C, 0x64, 0x01, 0x19, 0x16, 0x03, 0x63, 0x6F,
  0x6D, 0x31, 0x17, 0x30, 0x15, 0x06, 0x0A, 0x09, 0x92, 0x26, 0x89, 0x93, 0xF2, 0x2C,
  0x64, 0x01, 0x19, 0x16, 0x07, 0x65, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65, 0x31, 0x13,
  0x30, 0x11, 0x06, 0x03, 0x55, 0x04, 0x03, 0x13, 0x0A, 0x45, 0x78, 0x61, 0x6D, 0x70,
  0x6C, 0x65, 0x20, 0x43, 0x41, 0x30, 0x81, 0x9F, 0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86,
  0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01, 0x05, 0x00, 0x03, 0x81, 0x8D, 0x00, 0x30,
  0x81, 0x89, 0x02, 0x81, 0x81, 0x00, 0xC2, 0xD7, 0x97, 0x6D, 0x28, 0x70, 0xAA, 0x5B,
  0xCF, 0x23, 0x2E, 0x80, 0x70, 0x39, 0xEE, 0xDB, 0x6F, 0xD5, 0x2D, 0xD5, 0x6A, 0x4F,
  0x7A, 0x34, 0x2D, 0xF9, 0x22, 0x72, 0x47, 0x70, 0x1D, 0xEF, 0x80, 0xE9, 0xCA, 0x30,
  0x8C, 0x00, 0xC4, 0x9A, 0x6E, 0x5B, 0x45, 0xB4, 0x6E, 0xA5, 0xE6, 0x6C, 0x94, 0x0D,
  0xFA, 0x91, 0xE9, 0x40, 0xFC, 0x25, 0x9D, 0xC7, 0xB7, 0x68, 0x19, 0x56, 0x8F, 0x11,
  0x70, 0x6A, 0xD7, 0xF1, 0xC9, 0x11, 0x4F, 0x3A, 0x7E, 0x3F, 0x99, 0x8D, 0x6E, 0x76,
  0xA5, 0x74, 0x5F, 0x5E, 0xA4, 0x55, 0x53, 0xE5, 0xC7, 0x68, 0x36, 0x53, 0xC7, 0x1D,
  0x3B, 0x12, 0xA6, 0x85, 0xFE, 0xBD, 0x6E, 0xA1, 0xCA, 0xDF, 0x35, 0x50, 0xAC, 0x08,
  0xD7, 0xB9, 0xB4, 0x7E, 0x5C, 0xFE, 0xE2, 0xA3, 0x2C, 0xD1, 0x23, 0x84, 0xAA, 0x98,
  0xC0, 0x9B, 0x66, 0x18, 0x9A, 0x68, 0x47, 0xE9, 0x02, 0x03, 0x01, 0x00, 0x01, 0xA3,
  0x42, 0x30, 0x40, 0x30, 0x1D, 0x06, 0x03, 0x55, 0x1D, 0x0E, 0x04, 0x16, 0x04, 0x14,
  0x08, 0x68, 0xAF, 0x85, 0x33, 0xC8, 0x39, 0x4A, 0x7A, 0xF8, 0x82, 0x93, 0x8E, 0x70,
  0x6A, 0x4A, 0x20, 0x84, 0x2C, 0x32, 0x30, 0x0E, 0x06, 0x03, 0x55, 0x1D, 0x0F, 0x01,
  0x01, 0xFF, 0x04, 0x04, 0x03, 0x02, 0x01, 0x06, 0x30, 0x0F, 0x06, 0x03, 0x55, 0x1D,
  0x13, 0x01, 0x01, 0xFF, 0x04, 0x05, 0x30, 0x03, 0x01, 0x01, 0xFF, 0x30, 0x0D, 0x06,
  0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x05, 0x05, 0x00, 0x03, 0x81,
  0x81, 0x00, 0x6C, 0xF8, 0x02, 0x74, 0xA6, 0x61, 0xE2, 0x64, 0x04, 0xA6, 0x54, 0x0C,
  0x6C, 0x72, 0x13, 0xAD, 0x3C, 0x47, 0xFB, 0xF6, 0x65, 0x13, 0xA9, 0x85, 0x90, 0x33,
  0xEA, 0x76, 0xA3, 0x26, 0xD9, 0xFC, 0xD1, 0x0E, 0x15, 0x5F, 0x28, 0xB7, 0xEF, 0x93,
  0xBF, 0x3C, 0xF3, 0xE2, 0x3E, 0x7C, 0xB9, 0x52, 0xFC, 0x16, 0x6E, 0x29, 0xAA, 0xE1,
  0xF4, 0x7A, 0x6F, 0xD5, 0x7F, 0xEF, 0xB3, 0x95, 0xCA, 0xF3, 0x66, 0x88, 0x83, 0x4E,
  0xA1, 0x35, 0x45, 0x84, 0xCB, 0xBC, 0x9B, 0xB8, 0xC8, 0xAD, 0xC5, 0x5E, 0x46, 0xD9,
  0x0B, 0x0E, 0x8D, 0x80, 0xE1, 0x33, 0x2B, 0xDC, 0xBE, 0x2B, 0x92, 0x7E, 0x4A, 0x43,
  0xA9, 0x6A, 0xEF, 0x8A, 0x63, 0x61, 0xB3, 0x6E, 0x47, 0x38, 0xBE, 0xE8, 0x0D, 0xA3,
  0x67, 0x5D, 0xF3, 0xFA, 0x91, 0x81, 0x3C, 0x92, 0xBB, 0xC5, 0x5F, 0x25, 0x25, 0xEB,
  0x7C, 0xE7, 0xD8, 0xA1]

-- Appendix C.1: a v3 CA certificate with serial number 17, signed with sha1WithRSAEncryption.
example :
    let c1 := decode appendixC1
    c1.map (·.tbsCertificate.version) = some 2 ∧
      c1.map (·.tbsCertificate.serialNumber) = some 17 ∧
      c1.map (·.signatureAlgorithm.algorithm) = some [1, 2, 840, 113549, 1, 1, 5] ∧
      c1.map (·.tbsCertificate.validity.notBefore.value?) = some (some ⟨2004, 4, 30, 14, 25, 34⟩) ∧
      c1.map (fun c => (c.tbsCertificate.extensions.getD []).map fun e => (e.extnID, e.critical)) =
        some [([2, 5, 29, 14], false), ([2, 5, 29, 15], true), ([2, 5, 29, 19], true)] ∧
      c1.map (fun c => c.algorithmsMatch && extensionsDistinct (c.tbsCertificate.extensions.getD [])) =
        some true := by
  decide +kernel

example : Version.ofInt? 2 = some .v3 ∧ Version.ofInt? 3 = none := by decide

-- sha256WithRSAEncryption with NULL parameters, and 1.2.3 without parameters.
example : (AlgorithmIdentifier.toTlv ⟨[1, 2, 840, 113549, 1, 1, 11],
      some (.primitive Spec.Asn1.tagNull [])⟩).encode =
      [0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x0B, 0x05, 0x00] ∧
    (AlgorithmIdentifier.toTlv ⟨[1, 2, 3], none⟩).encode =
      [0x30, 0x04, 0x06, 0x02, 0x2A, 0x03] := by
  decide +kernel

-- Parameters: a NULL in the long form of the length is a NULL, a SEQUENCE is kept as received, a
-- constructed OCTET STRING is its octets, and an INTEGER not in the fewest octets is not one.
example :
    AlgorithmIdentifier.ofTlv? ⟨.universal, true, 16, [0x06, 0x02, 0x2A, 0x03, 0x05, 0x81, 0x00]⟩ =
      some ⟨[1, 2, 3], some (.primitive Spec.Asn1.tagNull [])⟩ ∧
    AlgorithmIdentifier.ofTlv? ⟨.universal, true, 16, [0x06, 0x02, 0x2A, 0x03, 0x30, 0x80, 0x00, 0x00]⟩ =
      some ⟨[1, 2, 3], some (.encoded [0x30, 0x80, 0x00, 0x00])⟩ ∧
    AlgorithmIdentifier.ofTlv? ⟨.universal, true, 16,
      [0x06, 0x02, 0x2A, 0x03, 0x24, 0x06, 0x04, 0x01, 0xAA, 0x04, 0x01, 0xBB]⟩ =
      some ⟨[1, 2, 3], some (.primitive Spec.Asn1.tagOctetString [0xAA, 0xBB])⟩ ∧
    AlgorithmIdentifier.ofTlv? ⟨.universal, true, 16, [0x06, 0x02, 0x2A, 0x03, 0x02, 0x02, 0x00, 0x01]⟩ =
      none := by
  decide +kernel

-- `CN=a` as a UTF8String, and the empty `Name`.
example : (Name.toTlv ⟨[[⟨[2, 5, 4, 3], .primitive Spec.Asn1.tagUtf8 [0x61]⟩]]⟩).encode =
      [0x30, 0x0C, 0x31, 0x0A, 0x30, 0x08, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0C, 0x01, 0x61] ∧
    (Name.toTlv ⟨[]⟩).encode = [0x30, 0x00] := by decide +kernel

-- An `AttributeValue`: a PrintableString of any octets, a SEQUENCE as received; not a
-- VisibleString, a UTF8String that is not UTF-8, or a BMPString of a surrogate.
example :
    attributeValue? (Tlv.primitive Spec.Asn1.tagPrintable [0x2A]) [0x13, 0x01, 0x2A] =
      some (.primitive Spec.Asn1.tagPrintable [0x2A]) ∧
    attributeValue? ⟨.universal, true, 16, []⟩ [0x30, 0x00] = some (.encoded [0x30, 0x00]) ∧
    attributeValue? (Tlv.primitive 26 [0x61]) [0x1A, 0x01, 0x61] = none ∧
    attributeValue? (Tlv.primitive Spec.Asn1.tagUtf8 [0xC3, 0x28]) [0x0C, 0x02, 0xC3, 0x28] = none ∧
    attributeValue? (Tlv.primitive Spec.Asn1.tagBmp [0xD8, 0x00]) [0x1E, 0x02, 0xD8, 0x00] = none := by
  decide +kernel

-- An RDN without attributes, and one whose attributes are not in ascending order.
example : rdnValid [] = false ∧
    rdnValid [⟨[2, 5, 4, 3], .primitive Spec.Asn1.tagUtf8 [0x62]⟩,
      ⟨[2, 5, 4, 3], .primitive Spec.Asn1.tagUtf8 [0x61]⟩] = false ∧
    rdnValid [⟨[2, 5, 4, 3], .primitive Spec.Asn1.tagUtf8 [0x61]⟩,
      ⟨[2, 5, 4, 3], .primitive Spec.Asn1.tagUtf8 [0x62]⟩] = true := by decide +kernel

-- A UTCTime; one without seconds is not a `Time`; one of 13 other octets is, but not a time.
example : (Time.toTlv ⟨.utc, format .utc ⟨2026, 1, 1, 0, 0, 0⟩⟩).encode =
      [0x17, 0x0D, 0x32, 0x36, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5A] ∧
    Time.ofTlv? (Tlv.primitive Spec.Asn1Time.tagUtcTime
      [0x32, 0x36, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x5A]) = none ∧
    (Time.ofTlv? (Tlv.primitive Spec.Asn1Time.tagUtcTime (List.replicate 13 0x61))).map
      (·.value?) = some none := by
  decide +kernel

-- basicConstraints (2.5.29.19) with an empty value: `critical` is written only when TRUE.
example : (Extension.toTlv ⟨[2, 5, 29, 19], true, [0x30, 0x00]⟩).encode =
      [0x30, 0x0C, 0x06, 0x03, 0x55, 0x1D, 0x13, 0x01, 0x01, 0xFF, 0x04, 0x02, 0x30, 0x00] ∧
    (Extension.toTlv ⟨[2, 5, 29, 19], false, [0x30, 0x00]⟩).encode =
      [0x30, 0x09, 0x06, 0x03, 0x55, 0x1D, 0x13, 0x04, 0x02, 0x30, 0x00] := by decide +kernel

public def tinyAlgorithm : AlgorithmIdentifier := ⟨[1, 2, 3], none⟩

/-- A v1 certificate with serial number 1, empty names, an empty key and an empty signature. -/
public def tinyTbs : TBSCertificate :=
  { version := 0, serialNumber := 1, signature := tinyAlgorithm, issuer := ⟨[]⟩,
    validity := ⟨⟨.utc, format .utc ⟨2026, 1, 1, 0, 0, 0⟩⟩, ⟨.utc, format .utc ⟨2027, 1, 1, 0, 0, 0⟩⟩⟩,
    subject := ⟨[]⟩, subjectPublicKeyInfo := ⟨tinyAlgorithm, ⟨0, []⟩, true, true⟩, issuerUniqueID := none,
    subjectUniqueID := none, extensions := none }

public def tinyCertificate : Certificate := Certificate.ofParts tinyTbs tinyAlgorithm ⟨0, []⟩

def tinyDer : List UInt8 :=
  [0x30, 0x43,
    0x30, 0x38,
      0x02, 0x01, 0x01,
      0x30, 0x04, 0x06, 0x02, 0x2A, 0x03,
      0x30, 0x00,
      0x30, 0x1E,
        0x17, 0x0D, 0x32, 0x36, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5A,
        0x17, 0x0D, 0x32, 0x37, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x5A,
      0x30, 0x00,
      0x30, 0x09, 0x30, 0x04, 0x06, 0x02, 0x2A, 0x03, 0x03, 0x01, 0x00,
    0x30, 0x04, 0x06, 0x02, 0x2A, 0x03,
    0x03, 0x01, 0x00]

example : tinyCertificate.encode = tinyDer ∧ decode tinyDer = some tinyCertificate := by
  decide +kernel

/-- The same certificate as v3, with a critical basicConstraints. -/
def tinyV3 : Certificate :=
  Certificate.ofParts
    { tinyTbs with version := 2, extensions := some [⟨[2, 5, 29, 19], true, [0x30, 0x00]⟩] }
    tinyAlgorithm ⟨0, []⟩

example : decode tinyV3.encode = some tinyV3 := by decide +kernel

-- A key algorithm OID of 586 contents octets decodes, one of 587 does not.
example :
    let withKeyOid (n : Nat) := Certificate.ofParts { tinyTbs with
      subjectPublicKeyInfo := ⟨⟨1 :: 2 :: List.replicate n 1, none⟩, ⟨0, []⟩, true, true⟩ }
      tinyAlgorithm ⟨0, []⟩
    (decode (withKeyOid 585).encode).isSome = true ∧ decode (withKeyOid 586).encode = none := by
  decide +kernel

-- A `subjectPublicKeyInfo` whose length has 4 octets after the first is read by OpenSSL's key
-- decoders; one with 5 decodes, but its key does not.
example :
    (decode ([0x30, 0x47, 0x30, 0x3C] ++ (tinyDer.drop 4).take 0x2D ++ [0x30, 0x84, 0, 0, 0, 0x09] ++
      tinyDer.drop 0x33)).map (·.tbsCertificate.subjectPublicKeyInfo.keyDecodable) = some true ∧
    (decode ([0x30, 0x48, 0x30, 0x3D] ++ (tinyDer.drop 4).take 0x2D ++
      [0x30, 0x85, 0, 0, 0, 0, 0x09] ++ tinyDer.drop 0x33)).map
      (·.tbsCertificate.subjectPublicKeyInfo.keyDecodable) = some false := by
  decide +kernel

/-- A certificate whose `TBSCertificate` has the given components, the rest as in
`tinyCertificate`. -/
def tinyWith (components : List Tlv) : List UInt8 :=
  (Tlv.sequence [Tlv.sequence components, tinyAlgorithm.toTlv, BitString.toTlv ⟨0, []⟩]).encode

/-- The components of `tinyTbs`, from `serialNumber` to `subjectPublicKeyInfo`. -/
def tinyFixed : List Tlv :=
  [intTlv 1, tinyAlgorithm.toTlv, Name.toTlv ⟨[]⟩, tinyTbs.validity.toTlv, Name.toTlv ⟨[]⟩,
    tinyTbs.subjectPublicKeyInfo.toTlv]

example : tinyWith tinyFixed = tinyDer := by decide +kernel

-- A long-form SPKI length is accepted as BER and recorded as non-DER, with or without a version.
example :
    let spki := tinyTbs.subjectPublicKeyInfo.toTlv
    let beforeKey := (tinyFixed.take 5).flatMap Tlv.encode
    let keyBytes := [0x30, 0x81, UInt8.ofNat spki.contents.length] ++ spki.contents
    let tbs (version : List UInt8) : Tlv :=
      { Tlv.sequence [] with contents := version ++ beforeKey ++ keyBytes }
    [[], (Tlv.explicit 0 (intTlv 2)).encode].map (fun v =>
      (TBSCertificate.ofTlv? (tbs v)).map (·.subjectPublicKeyInfo.receivedAsDer)) =
      [some false, some false] := by decide +kernel

-- BER: the TBSCertificate of the indefinite form is signed as received; an explicit `[0] v1`,
-- version 3, an explicit `critical FALSE`, an empty `[3]` SEQUENCE and a signature with one
-- unused bit and no octets decode.
example :
    (decode ([0x30, 0x80, 0x30, 0x80] ++ (tinyDer.drop 4).take 0x38 ++ [0x00, 0x00] ++
      (tinyDer.drop (4 + 0x38)) ++ [0x00, 0x00])).map (fun c => (c.tbsCertificate, c.tbsOctets)) =
      some (tinyTbs, [0x30, 0x80] ++ (tinyDer.drop 4).take 0x38 ++ [0x00, 0x00]) ∧
    (decode (tinyWith (Tlv.explicit 0 (intTlv 0) :: tinyFixed))).map
      (·.tbsCertificate.version) = some 0 ∧
    (decode (tinyWith (Tlv.explicit 0 (intTlv 3) :: tinyFixed))).map
      (·.tbsCertificate.version) = some 3 ∧
    (decode (tinyWith (Tlv.explicit 0 (intTlv 2) :: tinyFixed ++
      [Tlv.explicit 3 (Tlv.sequence [Tlv.sequence [oidTlv [2, 5, 29, 19],
        Tlv.primitive tagBool [0x00], Tlv.primitive tagOctetString [0x30, 0x00]]])]))).map
      (·.tbsCertificate.extensions) = some (some [⟨[2, 5, 29, 19], false, [0x30, 0x00]⟩]) ∧
    (decode (tinyWith (Tlv.explicit 0 (intTlv 2) :: tinyFixed ++
      [Tlv.explicit 3 (Tlv.sequence [])]))).map (·.tbsCertificate.extensions) = some (some []) ∧
    (decode (Certificate.ofParts tinyTbs tinyAlgorithm ⟨1, []⟩).encode).isSome = true := by
  decide +kernel

-- Not BER or not a certificate: the serial number as `02 02 00 01`, and an octet after the end.
example :
    decode (tinyWith (Tlv.primitive tagInt [0x00, 0x01] :: tinyFixed.tail)) = none ∧
    decode (tinyDer ++ [0x00]) = none ∧ decodePrefix (tinyDer ++ [0x00]) = some (tinyCertificate, [0x00]) := by
  decide +kernel

-- `decode` does not check that the extensions are distinct and the algorithm identifiers match.
example :
    let bc := (⟨[2, 5, 29, 19], false, [0x30, 0x00]⟩ : Extension)
    let twice := { tinyTbs with version := 2, extensions := some [bc, bc] }
    (decode (Certificate.ofParts twice tinyAlgorithm ⟨0, []⟩).encode).isSome = true ∧
      extensionsDistinct (twice.extensions.getD []) = false ∧
      tinyCertificate.algorithmsMatch = true ∧
      Certificate.algorithmsMatch { tinyCertificate with signatureAlgorithm := ⟨[1, 2, 4], none⟩ } =
        false := by
  decide +kernel

end Spec.X509
