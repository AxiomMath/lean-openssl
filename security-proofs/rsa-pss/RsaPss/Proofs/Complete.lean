module

import all RsaVerify
import all RsaPss.Proofs.Scheme
import all RsaPss.Proofs.Key
import all RsaPss.Proofs.Natural
import all RsaPss.Proofs.SignVerify
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import all RsaPss.Proofs.Euf.Bridge
import all CeilDiv

open OracleSpec OracleComp

namespace RsaPss.Proofs

variable {L : Nat}

private def ofId {α : Type} (x : Id α) : ProbComp α := pure (Id.run x)

private theorem ofId_pure {α : Type} (a : α) : ofId (pure a : Id α) = pure a := rfl

private theorem ofId_bind {α β : Type} (x : Id α) (g : α → Id β) :
    ofId (x >>= g) = ofId x >>= fun a => ofId (g a) := by
  simp only [ofId, pure_bind]; rfl

private theorem simulateQ_hashQuery (f : QueryImpl (hashSpec L) Id) (x : List UInt8) :
    simulateQ (unifFwdAnswerImpl f) (hashQuery x : OracleComp (unifSpec + hashSpec L) _) =
      pure (f x) := by
  simp [unifFwdAnswerImpl, hashQuery]
  rfl

private theorem simulateQ_sign (f : QueryImpl (hashSpec L) Id) (sk : SecretKey) (salt M : List UInt8) :
    simulateQ (unifFwdAnswerImpl f) (pssSignWith hashQuery sk salt M) =
      pure (pssSignWith (m := Id) f sk salt M) := by
  rw [pssSignWith_natural (fun x => simulateQ (unifFwdAnswerImpl f) x)
    (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g)]
  simp only [simulateQ_hashQuery]
  exact (pssSignWith_natural ofId ofId_pure ofId_bind f sk salt M).symm

private theorem simulateQ_verify (f : QueryImpl (hashSpec L) Id) (n e : Nat) (M S : List UInt8)
    (sLen : Nat) :
    simulateQ (unifFwdAnswerImpl f) (pssVerifyWith hashQuery n e M S sLen) =
      pure (pssVerifyWith (m := Id) f n e M S sLen) := by
  rw [pssVerifyWith_natural (fun x => simulateQ (unifFwdAnswerImpl f) x)
    (fun a => simulateQ_pure _ a) (fun x g => simulateQ_bind _ x g)]
  simp only [simulateQ_hashQuery]
  exact (pssVerifyWith_natural ofId ofId_pure ofId_bind f n e M S sLen).symm

theorem complete (G : ProbComp RsaKey) (hL : 0 < L)
    (hkeys : ∀ key ∈ support G, Spec.RsaVerify.publicKeyOk key.n key.e = true ∧
      2 * L + 2 ≤ Spec.ceilDiv (Spec.Modarith.bits key.n - 1) 8) :
    (scheme L G).PerfectlyComplete (ProbCompRuntime.rom (hashSpec L)) := by
  intro msg
  show 𝒟[(simulateQ (hashSpec L).romImpl _).run' ∅] {x | x = true} = 1
  rw [evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff]
  intro f _
  rw [OracleComp.evalDist_apply_setOf_eq_one_iff_forall_mem_support]
  intro b hb
  simp only [scheme, pssSign, simulateQ_bind, simulateQ_sign,
    simulateQ_verify] at hb
  simp [unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left, keyGen] at hb
  obtain ⟨key, hk, salt, rfl⟩ := hb
  obtain ⟨hok, hroom⟩ := hkeys key hk
  unfold Spec.ceilDiv at hroom
  exact pssVerifyWith_pssSignWith_id hL f (by omega) hok (rsa_inverse key)
    salt.toList msg salt.length_toList

theorem emsaPssVerifyWith_short (f : QueryImpl (hashSpec L) Id) (M EM : List UInt8)
    (emBits sLen : Nat) (h : Spec.ceilDiv emBits 8 < L + sLen + 2) :
    emsaPssVerifyWith (m := Id) f M EM emBits sLen = false := by
  unfold emsaPssVerifyWith
  simp only [h, ↓reduceIte]
  split <;> rfl

theorem pssVerifyWith_short (f : QueryImpl (hashSpec L) Id) (n e : Nat) (M S : List UInt8)
    (hsmall : Spec.Modarith.bits n < 8 * (2 * L + 2) - 6) :
    pssVerifyWith (m := Id) f n e M S L = false := by
  have h : Spec.ceilDiv (Spec.Modarith.bits n - 1) 8 < L + L + 2 := by
    simp only [Spec.ceilDiv]; omega
  unfold pssVerifyWith
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact emsaPssVerifyWith_short f M _ _ L h

theorem rejected {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    (n e d : Nat) (h : Spec.RsaVerify.publicKeyOk n e = false ∨
      Spec.Modarith.bits n < 8 * (2 * L + 2) - 6) :
    Pr{let b ← (simulateQ (hashSpec L).romImpl (Euf.expKey G adv n e d)).run' ∅}[b = true] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro b hb
  rw [StateT.run'_eq, support_map, Set.mem_image] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  obtain ⟨f, -, ha⟩ :=
    (exists_agreesWithFn_mem_support_simulateQ_unifFwdAnswerImpl_iff
      (Euf.expKey G adv n e d) ∅ z.1).2 ⟨z.2, hz⟩
  have hv : ∀ M S, pssVerifyWith (m := Id) f n e M S L = false := by
    intro M S
    rcases h with hok | hshort
    · unfold pssVerifyWith
      simp [Spec.RsaVerify.rsavp1, hok, pure]
    · exact pssVerifyWith_short f n e M S hshort
  simp only [Euf.expKey, scheme, simulateQ_bind, simulateQ_pure, simulateQ_verify, hv] at ha
  simp at ha
  simp [ha.2]

end RsaPss.Proofs
