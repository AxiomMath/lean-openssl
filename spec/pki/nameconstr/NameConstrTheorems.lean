module

public import NameConstr
import all NameConstr
import all Punycode
-- `decide` in the examples unfolds `List.splitOn`, which core does not expose to a module.
import all Init.Data.List.SplitOn.Basic
import all Byte

/-!
# X.509 name constraints: theorems and examples for `NameConstr.lean`

Sources:
- Examples: §4.2.1.10, RFC 9549 §2.2 and RFC 9598 §6
-/

namespace Spec.NameConstr

/-! ## Theorems -/

private theorem usable_match {s : Subtree} {n : GeneralName} (h : cannotUse s n = none) :
    s.minimumOrMaximum = false ∧ compareSubtree s n = .ok (subtreeMatches s n) := by
  unfold cannotUse compareSubtree subtreeMatches at *
  generalize compareForm n.form s.value n.value = c at *
  obtain ⟨ok, m⟩ := c
  cases hm : s.minimumOrMaximum <;> cases hn : n.badSyntax <;> cases ok <;> cases m <;>
    simp_all [Option.elim, bind, Except.bind, throw, throwThe]

/-- If every subtree that applies to a name can be used for it, the check accepts exactly when
each name is in a permitted subtree, if one applies, and in no excluded subtree. -/
public theorem nameConstraintsCheck_eq_none_iff (ss : List Subtree) (names : List GeneralName)
    (h : ∀ n ∈ names, ∀ s ∈ ss, selects s n = true → cannotUse s n = none) :
    nameConstraintsCheck ss names = none ↔ ∀ n ∈ names,
      ((∃ s ∈ ss, s.excluded = false ∧ selects s n = true) →
        ∃ s ∈ ss, s.excluded = false ∧ selects s n = true ∧ subtreeMatches s n = true) ∧
      ∀ s ∈ ss, s.excluded = true → selects s n = true → subtreeMatches s n = false := by
  have hperm : ∀ (n : GeneralName) (L : List Subtree), (∀ s ∈ L, cannotUse s n = none) →
      ∀ m, permittedMatch n L m = .ok (m || L.any (subtreeMatches · n)) := by
    intro n L hL
    induction L with
    | nil => intro m; simp [permittedMatch]
    | cons s ss ih =>
      intro m
      have hs := hL s (by simp)
      obtain ⟨hmm, hcmp⟩ := usable_match hs
      cases m
      · simp only [permittedMatch, hcmp, Except.bind, Bool.false_eq_true, ↓reduceIte, List.any_cons,
          Bool.false_or]
        rw [ih (fun t ht => hL t (by simp [ht]))]
      · simp only [permittedMatch, hmm, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
        rw [ih (fun t ht => hL t (by simp [ht]))]; rfl
  unfold nameConstraintsCheck
  rw [List.findSome?_eq_none_iff]
  refine forall₂_congr fun n hn => ?_
  have hn' : ∀ s ∈ ss.filter (selects · n), cannotUse s n = none := fun s hs =>
    h n hn s (List.mem_filter.1 hs).1 (List.mem_filter.1 hs).2
  unfold nameRejection
  dsimp only
  rw [hperm n _ (fun s hs => hn' s (List.mem_filter.1 hs).1) false]
  simp only [Bool.false_or]
  have hex : ((ss.filter (selects · n)).filter (·.excluded)).findSome? (fun s =>
      excludedRejection s n) = none ↔
      ∀ s ∈ ss, s.excluded = true → selects s n = true → subtreeMatches s n = false := by
    rw [List.findSome?_eq_none_iff]
    simp only [List.mem_filter, and_imp]
    constructor
    · intro hx s hs he hsel
      have := hx s hs hsel he
      rw [excludedRejection, (usable_match (hn' s (List.mem_filter.2 ⟨hs, hsel⟩))).2] at this
      cases hm : subtreeMatches s n <;> simp_all
    · intro hx s hs hsel he
      rw [excludedRejection, (usable_match (hn' s (List.mem_filter.2 ⟨hs, hsel⟩))).2, hx s hs he hsel]
  have hif : ∀ (b : Bool) (x : Option Rejection),
      ((if b = true then some Rejection.constraint else x) = none) ↔ (b = false ∧ x = none) := by
    intro b x; cases b <;> simp
  rw [hif, hex]
  apply and_congr_left'
  rw [Bool.and_eq_false_iff]
  constructor
  · rintro (he | hany) ⟨t, ht, hte, htsel⟩
    · have : t ∈ (ss.filter (selects · n)).filter (!·.excluded) := by simp [ht, htsel, hte]
      simp only [Bool.not_eq_false', List.isEmpty_iff] at he
      simp [he] at this
    · simp only [Bool.not_eq_false', List.any_eq_true, List.mem_filter, Bool.not_eq_true'] at hany
      obtain ⟨u, ⟨⟨hu, husel⟩, hue⟩, hum⟩ := hany
      exact ⟨u, hu, hue, husel, hum⟩
  · intro himp
    cases hp : ((ss.filter (selects · n)).filter (!·.excluded)).isEmpty
    · right
      obtain ⟨t, ht⟩ := List.isEmpty_eq_false_iff_exists_mem.1 hp
      simp only [List.mem_filter, Bool.not_eq_true'] at ht
      obtain ⟨u, hu, hue, husel, hum⟩ := himp ⟨t, ht.1.1, ht.2, ht.1.2⟩
      simp only [Bool.not_eq_false', List.any_eq_true, List.mem_filter, Bool.not_eq_true']
      exact ⟨u, ⟨⟨hu, husel⟩, hue⟩, hum⟩
    · left; rfl

/-! ## Examples -/

open Spec.Byte (asciiCaseFoldLower dot)

-- §4.2.1.10: the `dNSName` constraints `host.example.com`, the root and (OpenSSL) `.example.com`.
example :
    dnsNameMatchesConstraint "host.example.com".toUTF8.toList
        "www.host.example.com".toUTF8.toList = true ∧
      dnsNameMatchesConstraint "host.example.com".toUTF8.toList
        "host1.example.com".toUTF8.toList = false ∧
      dnsNameMatchesConstraint "host.example.com".toUTF8.toList
        "HOST.Example.COM".toUTF8.toList = true ∧
      dnsNameMatchesConstraint [] "www.example.com".toUTF8.toList = true ∧
      dnsNameMatchesConstraint ".example.com".toUTF8.toList "www.example.com".toUTF8.toList ∧
      dnsNameMatchesConstraint ".example.com".toUTF8.toList ".example.com".toUTF8.toList ∧
      !dnsNameMatchesConstraint ".example.com".toUTF8.toList "example.com".toUTF8.toList := by
  decide +kernel

-- §4.2.1.10: the URI constraints `.example.com` and `host.example.com`.
example :
    hostMatchesConstraint ".example.com".toUTF8.toList "host.example.com".toUTF8.toList = true ∧
      hostMatchesConstraint ".example.com".toUTF8.toList
        "my.host.example.com".toUTF8.toList = true ∧
      hostMatchesConstraint ".example.com".toUTF8.toList "example.com".toUTF8.toList = false ∧
      hostMatchesConstraint "host.example.com".toUTF8.toList
        "host.example.com".toUTF8.toList = true ∧
      hostMatchesConstraint "host.example.com".toUTF8.toList
        "www.host.example.com".toUTF8.toList = false ∧
      hostMatchesConstraint ".example.com".toUTF8.toList "badexample.com".toUTF8.toList = false ∧
      hostMatchesConstraint ".example.com".toUTF8.toList "A.EXAMPLE.COM".toUTF8.toList = true := by
  decide +kernel

-- RFC 9549 §2.2: the rfc822Name constraints `example.com` and `.example.com`.
example :
    emailMatchesConstraint "example.com".toUTF8.toList "root@example.com".toUTF8.toList = true ∧
      emailMatchesConstraint "example.com".toUTF8.toList
        "root@mail.example.com".toUTF8.toList = false ∧
      emailMatchesConstraint ".example.com".toUTF8.toList
        "root@mail.example.com".toUTF8.toList = true ∧
      emailMatchesConstraint ".example.com".toUTF8.toList "root@example.com".toUTF8.toList = false ∧
      mailHost "\"a@b\"@example.com".toUTF8.toList = "example.com".toUTF8.toList := by
  decide +kernel

-- OpenSSL: the mailbox constraints `root@example.com` and `@example.com`.
example :
    emailMatchesConstraint "root@example.com".toUTF8.toList "root@EXAMPLE.com".toUTF8.toList ∧
      !emailMatchesConstraint "root@example.com".toUTF8.toList "Root@example.com".toUTF8.toList ∧
      !emailMatchesConstraint "root@example.com".toUTF8.toList
        "root@mail.example.com".toUTF8.toList ∧
      emailMatchesConstraint "@example.com".toUTF8.toList "anyone@example.com".toUTF8.toList := by
  decide +kernel

-- §4.2.1.10: the subnet 192.0.2.0/24 is `C0 00 02 00 FF FF FF 00`.
example :
    ipAddressMatchesConstraint [0xC0, 0x00, 0x02, 0x00, 0xFF, 0xFF, 0xFF, 0x00]
        [192, 0, 2, 5] = true ∧
      ipAddressMatchesConstraint [0xC0, 0x00, 0x02, 0x00, 0xFF, 0xFF, 0xFF, 0x00]
        [192, 0, 3, 5] = false ∧
      ipAddressMatchesConstraint (List.replicate 32 0) [192, 0, 2, 5] = false := by
  decide +kernel

-- The excluded subtree decides, whatever the permitted subtrees say.
example :
    nameConstraintsCheck
        [{ form := .dns, excluded := false, value := "example.com".toUTF8.toList,
           minimumOrMaximum := false },
         { form := .dns, excluded := true, value := "internal.example.com".toUTF8.toList,
           minimumOrMaximum := false }]
        [{ form := .dns, value := "db.internal.example.com".toUTF8.toList }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .dns, excluded := false, value := "example.com".toUTF8.toList,
           minimumOrMaximum := false }]
        [{ form := .dns, value := "www.example.com".toUTF8.toList },
         { form := .ip, value := [192, 0, 2, 5] }] = none ∧
      nameConstraintsCheck [] [{ form := .dns, value := "example.com".toUTF8.toList }]
        = none := by
  decide +kernel

-- A rejection for a name that a subtree of its form cannot be compared with.
example :
    nameConstraintsCheck
        [{ form := .ip, excluded := false, value := [1, 2, 3, 4, 5], minimumOrMaximum := false }]
        [{ form := .ip, value := [192, 0, 2, 5] }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .ip, excluded := false, value := [1, 2, 3, 4, 5], minimumOrMaximum := false }]
        [{ form := .dns, value := "example.com".toUTF8.toList }] = none ∧
      nameConstraintsCheck
        [{ form := .uri, excluded := true, value := ".example.com".toUTF8.toList,
           minimumOrMaximum := false }]
        [{ form := .uri, value := "urn:x".toUTF8.toList, badSyntax := true }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .email, excluded := true, value := "root@example.com".toUTF8.toList,
           minimumOrMaximum := false }]
        [{ form := .email, value := [0x72, 0, 0x6F, 0x74] ++ "@example.com".toUTF8.toList }]
        = some .constraint ∧
      nameConstraintsCheck
        [{ form := .email, excluded := true, value := "root@example.com".toUTF8.toList,
           minimumOrMaximum := false }]
        [{ form := .email, value := "root@example.com".toUTF8.toList }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .x400Address, excluded := true, value := [], minimumOrMaximum := false }]
        [{ form := .x400Address, value := [] }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .x400Address, excluded := true, value := [], minimumOrMaximum := false }]
        [{ form := .dns, value := "www.example.com".toUTF8.toList }] = none ∧
      nameConstraintsCheck
        [{ form := .other, excluded := false, value := [1, 2, 3], minimumOrMaximum := false }]
        [{ form := .other, value := [1, 2, 3] }] = some .constraint ∧
      nameConstraintsCheck
        [{ form := .other, excluded := false, value := [9], minimumOrMaximum := false }]
        [{ form := .other, value := [1, 2, 3] }] = none ∧
      nameConstraintsCheck
        [{ form := .dns, excluded := false, value := "example.com".toUTF8.toList,
           minimumOrMaximum := true }]
        [{ form := .dns, value := "www.example.com".toUTF8.toList }] = some .constraint := by
  decide +kernel

-- OpenSSL stops at the first permitted subtree that matches. For an `SmtpUTF8Mailbox` (RFC 9598
-- §6) it decodes the A-labels of an rfc822Name constraint, and puts a second period before a
-- constraint that begins with one.
example :
    let ip (v : List UInt8) : Subtree :=
      { form := .ip, excluded := false, value := v, minimumOrMaximum := false }
    let email (c : String) : Subtree :=
      { form := .email, excluded := false, value := c.toUTF8.toList, minimumOrMaximum := false }
    let smtp (a : String) : GeneralName := { form := .smtpUtf8Mailbox, value := a.toUTF8.toList }
    let host : GeneralName := { form := .ip, value := [1, 2, 3, 4] }
    nameConstraintsCheck [ip [1, 2, 3, 4, 255, 255, 255, 255], ip [1, 2, 3, 4, 5]] [host] =
        none ∧
      nameConstraintsCheck [ip [1, 2, 3, 4, 5], ip [1, 2, 3, 4, 255, 255, 255, 255]] [host] =
        some .constraint ∧
      nameConstraintsCheck [email "xn--bcher-kva.example"] [smtp "用户@bücher.example"] = none ∧
      nameConstraintsCheck [email "bücher.example"] [smtp "用户@BüCHER.example"] = none ∧
      nameConstraintsCheck [email ".example"] [smtp "u@host.example"] = some .constraint ∧
      nameConstraintsCheck [email ".example"] [smtp "u@host..example"] = none ∧
      nameConstraintsCheck [email "xn--?.example"] [smtp "u@host.example"] = some .undecodable := by
  decide +kernel

end Spec.NameConstr
