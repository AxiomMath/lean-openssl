module

import all RsaPss.Proofs.Euf.Extract
import all RsaPss.Proofs.Euf.Budget

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal
open Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Euf

open Reduction

variable {L : ℕ}

section Budget

variable {ι : Type} {spec : OracleSpec ι}

theorem EBound.mono {α : Type} (ε : ι → ℝ≥0∞) (g : ι → ℕ) (oa : OracleComp spec α) :
    ∀ {E G E' G'}, E ≤ E' → G ≤ G' → EBound ε g oa E G → EBound ε g oa E' G' := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind t k ih =>
    intro E G E' G' hE hG hb
    rw [EBound, isQueryBound_query_bind_iff] at hb ⊢
    exact ⟨⟨hb.1.1.trans hE, by have := hb.1.2; simp only at this ⊢; omega⟩,
      fun u => ih u (tsub_le_tsub_right hE _) (by simp only; omega) (hb.2 u)⟩

theorem ebound_of_wbound {α : Type} (w g : ι → ℕ) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (oa : OracleComp spec α) : ∀ {M G : ℕ}, WBound w g oa M G →
      EBound (fun t => (w t : ℝ≥0∞) * δ) g oa ((M : ℝ≥0∞) * δ) G := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind t k ih =>
    intro M G hb
    rw [WBound, isQueryBound_query_bind_iff] at hb
    rw [EBound, isQueryBound_query_bind_iff]
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    simp only at hw hg hk ⊢
    refine ⟨⟨by gcongr, hg⟩, fun u => ?_⟩
    refine EBound.mono _ _ _ (le_of_eq ?_) le_rfl (ih u (hk u))
    rw [ENNReal.natCast_sub, ENNReal.sub_mul (fun _ _ => hδ)]

end Budget

noncomputable def εO (δ : ℝ≥0∞) : (ForgerOracles L).Domain → ℝ≥0∞
  | .inl _ => 0
  | .inr _ => 2 * δ

def wSign : (ForgerOracles L).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem ebound_of_queryBound (δ : ℝ≥0∞) (hδ : δ ≠ ⊤) {α : Type}
    (oa : OracleComp (ForgerOracles L) α) {qS qH : ℕ} (hQ : queryBound oa qS qH) :
    EBound (εO (L := L) δ) gO3 oa (qS * (2 * δ))
      (qH * 1 + qS * 2) := by
  have hW := wbound_of_queryBound_gen (wSign (L := L)) gO3 0 1 1 2
    (fun _ => ⟨rfl, rfl⟩) (fun X => ⟨le_rfl, le_rfl⟩)
    (fun _ => ⟨le_rfl, le_rfl⟩) oa hQ
  have hE := ebound_of_wbound _ _ (2 * δ) (ENNReal.mul_ne_top (by norm_num) hδ) oa hW
  have hε : (fun t => (wSign (L := L) t : ℝ≥0∞) * (2 * δ)) = εO (L := L) δ := by
    funext t; rcases t with _ | _ <;> simp [wSign, εO]
  rw [hε] at hE
  simpa using hE

def gH (B : ℕ) (X : List UInt8) : ℕ := if isMPrime L X then B + 1 else 1

def wH (X : List UInt8) : ℕ := if isMPrime L X then 1 else 0

theorem wbound_verify (hL : 0 < L) (n e : ℕ) (M S : List UInt8) :
    WBound (wH (L := L)) (gH (L := L) (mgfBlocks L n)) (pssVerifyWith (hq (L := L)) n e M S L) 2
      (3 * mgfBlocks L n + 2) := by
  set B := mgfBlocks L n
  obtain ⟨E, R', hE, hR'⟩ := verify_split n e M S hL
  rw [hE]
  cases E
  · simp only [Bool.false_eq_true, ite_false]
    have hshort : ∀ X : List UInt8, X.length ≤ L + 4 → wH (L := L) X ≤ 0 ∧ gH (L := L) B X ≤ 1 := by
      intro X hX
      have := not_isMPrime_of_length hX
      simp [wH, gH, this]
    have hall : ∀ X : List UInt8, wH (L := L) X ≤ 1 ∧ gH (L := L) B X ≤ B + 1 := by
      intro X; simp only [wH, gH]; constructor <;> split <;> omega
    have := WBound.bind wH (gH B) (WBound.query wH (gH B) (spec := hashSpec L) M
      (hall M).1 (hall M).2) fun v => hR' wH (gH B) 0 1 1 (B + 1) hshort hall v
    exact WBound.mono _ _ _ (by omega) (by omega) this
  · exact WBound.pure _ _ _ _ _

theorem ebound_verify (hL : 0 < L) (n e : ℕ) (M S : List UInt8) :
    EBound (fun _ => 0) (gH (L := L) (mgfBlocks L n)) (pssVerifyWith (hq (L := L)) n e M S L) 0
      (3 * mgfBlocks L n + 2) := by
  have := ebound_of_wbound _ _ 0 ENNReal.zero_ne_top _ (wbound_verify hL n e M S)
  simpa using this

theorem verify_facts (hL : 0 < L) (n e : ℕ) (M S : List UInt8) (s : St L)
    (hI : Inv3 (mgfBlocks L n) s) :
    ∀ z ∈ support ((simulateQ (hashEager (mgfBlocks L n))
      (pssVerifyWith (hq (L := L)) n e M S L)).run s),
      Inv3 (mgfBlocks L n) z.2 ∧ CExt s z.2 ∧
      (∀ f : List UInt8 → Vector UInt8 L, (∀ X u, z.2.cache X = some u → f X = u) →
        z.1 = pssVerifyWith (m := Id) f n e M S L) ∧
      (z.1 = true → (z.2.cache M).isSome) := by
  set B := mgfBlocks L n
  intro z hz
  obtain ⟨h1, h2, h3⟩ := run_eval (hashEager B) (Inv3 B) (fun X s hs => hashEager_eval_hyp B X s hs)
    _ s hI z hz
  refine ⟨h1, h2, fun f hf => ?_, fun hv => ?_⟩
  · rw [h3 f hf, ← pssVerifyWith_eq_simulateQ (m := Id) (fun X => (pure (f X) : Id _))]
    rfl
  · obtain ⟨E, R', hE, -⟩ := verify_split n e M S hL
    rw [hE] at hz
    cases E
    · simp only [Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      have hy' : y ∈ support ((hashEager B M).run s) := by simpa [hq] using hy
      obtain ⟨g1, -, -, g4, -⟩ := hashEager_supp B M s hI y hy'
      obtain ⟨-, k2, -⟩ := run_eval (hashEager B) (Inv3 B)
        (fun X s hs => hashEager_eval_hyp B X s hs) _ y.2 g1 z hz
      rw [k2 _ _ g4]; rfl
    · simp only [ite_true, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; cases hv

section Outer

variable (n e d yStar : ℕ) (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
  (hsize : bits n ≤ 16384) (hn : 0 < n) (hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x)
  (hinjY : RepOk n e yStar) (hinj1 : RepOk n e 1)

noncomputable abbrev redO : QueryImpl (ForgerOracles L) (StateT (Table L × ℕ) ProbComp) :=
  roImpl L n e yStar + signImpl L n e yStar

noncomputable abbrev g3O : QueryImpl (ForgerOracles L) (StateT (St L) ProbComp) :=
  outerB (hashEager (mgfBlocks L n)) (progEager (mgfBlocks L n)) (signEager n d)

include hL hbits hsize hn hinv hinjY hinj1 in
theorem ale_outer (S : ℕ) (t : (ForgerOracles L).Domain) (s : St L) (T : Table L × ℕ)
    (hR : TRel n e yStar s T) (hS : s.maxCandidates + gO3 t ≤ S) :
    ALe (((g3O n d) t).run s) (((redO (L := L) n e yStar) t).run T)
      (RelE noTries badF (TRel n e yStar)) (εO ((S : ℝ≥0∞) / 2 ^ (8 * L)) t) := by
  rcases t with (k | X) | M
  · change ALe ((unifB k).run s)
      ((liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T) _ _
    have hT : (liftM (unifSpec.query k) : StateT (Table L × ℕ) ProbComp _).run T =
        (fun u => (u, T)) <$> (liftM (unifSpec.query k) : ProbComp _) := by simp
    rw [unifB_run, hT]
    exact (ALe.of_coupling' (liftM (unifSpec.query k) : ProbComp _) (fun u => (u, s))
      (fun u => (u, T)) (EvalDistEq.refl _) (EvalDistEq.refl _)
      fun _ _ => Or.inr (Or.inr ⟨rfl, hR⟩)).mono (fun _ _ h => h) zero_le
  · exact ale_hash hL hbits hsize hn hinjY X s T hR
  · exact ale_sign n e d yStar hL hbits hsize hn hinv hinjY hinj1 M s T hR S (by simpa [gO3] using hS)

end Outer

theorem noTries_hashImpl (n e yStar : ℕ) (X : List UInt8) (T : Table L × ℕ) (hT : noTries T) :
    ∀ z ∈ support ((hashImpl L n e yStar X).run T), noTries z.2 := fun z hz =>
  Nat.eq_zero_of_le_zero ((hashImpl_tries_le n e yStar X T z hz).trans_eq hT)

theorem noTries_redO (n e yStar : ℕ) (t : (ForgerOracles L).Domain) (T : Table L × ℕ)
    (hT : noTries T) : ∀ z ∈ support (((redO (L := L) n e yStar) t).run T), noTries z.2 :=
  fun z hz => Nat.eq_zero_of_le_zero ((redO_tries_le n e yStar t T z hz).trans_eq hT)

theorem simRun_eq (n e yStar tries : ℕ)
    (forger : Forger L) :
    simRun L n e yStar tries forger =
      (simulateQ (redO (L := L) n e yStar) (forger ⟨n, e⟩)).run ([], tries) >>= fun w =>
        (simulateQ (hashImpl L n e yStar) (pssVerifyWith (hq (L := L)) n e w.1.1 w.1.2 L)).run
          w.2 >>= fun w' => pure (w.1, w'.2) := by
  unfold simRun
  refine bind_congr fun ⟨MS, T⟩ => ?_
  simp only [pssVerifyWith_eq_simulateQ (hashImpl L n e yStar)]

theorem prEvent_noTries_simRun (n e yStar : ℕ) (hY : TryOk n e yStar)
    (h1 : TryOk n e 1) {u : ℝ≥0∞} (hu : u ≠ ⊤) (hL : 0 < L) (tries qS qH : ℕ)
    (forger : Forger L)
    (hQ : queryBound (forger ⟨n, e⟩) qS qH) :
    Pr{let w ← simRun L n e yStar tries forger}[noTries w.2] ≤ pot u (qH + 2 * qS + 2) tries := by
  classical
  have hW := wbound_of_queryBound_gen (cntO (L := L)) (fun _ => 0) 1 0 2 0 (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => ⟨le_rfl, le_rfl⟩) _ hQ
  rw [prEvent_eq_wp_indicator, simRun_eq]
  calc wp _ _ ≤ wp ((simulateQ (redO (L := L) n e yStar) (forger ⟨n, e⟩)).run ([], tries) >>=
          fun w => (simulateQ (hashImpl L n e yStar) (pssVerifyWith (hq (L := L)) n e w.1.1 w.1.2
            L)).run w.2 >>= fun w' => pure (w.1, w'.2)) (fun w => pot u 0 w.2.2) := by
        refine wp_mono _ fun w => ?_
        split
        · rename_i h; simp only [noTries] at h; rw [h]; exact one_le_pot_zero 0
        · exact zero_le
    _ ≤ wp ((simulateQ (redO (L := L) n e yStar) (forger ⟨n, e⟩)).run ([], tries))
          (fun w => pot u (0 + 2) w.2.2) := by
        rw [wp_bind]
        refine wp_mono _ fun w => ?_
        rw [wp_bind]
        simp only [wp_pure]
        refine wp_simulateQ_pot (hashImpl L n e yStar) (fun j T => pot u j T.2) (wH (L := L))
          (gH (L := L) (mgfBlocks L n)) (fun j T => pot_le_succ j T.2) (fun X j T => ?_) _
          (wbound_verify hL n e w.1.1 w.1.2) 0 w.2
        cases hM : isMPrime L X
        · simp only [wH, hM, Bool.false_eq_true, ite_false, add_zero]
          exact (wp_hashImpl_plain n e yStar X hM j T).le
        · simp only [wH, hM, ite_true]
          exact wp_hashImpl_pot n e yStar hu hY X j T
    _ ≤ pot u (0 + 2 + (qH * 1 + qS * 2)) ([], tries).2 :=
        wp_simulateQ_pot (redO (L := L) n e yStar) (fun j T => pot u j T.2) (cntO (L := L))
          (fun _ => 0) (fun j T => pot_le_succ j T.2)
          (fun t j T => wp_redO_pot n e yStar hu hY h1 t j T) _ hW _ _
    _ = pot u (qH + 2 * qS + 2) tries := by congr 1; ring

section Game

variable (n e d yStar : ℕ) (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)

def Good3 (z : Out L × St L) : Prop := Win z ∧ ¬ Coll z ∧ z.2.bad = false

include hL hbits in
theorem game3_le_simRun {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
    {p q x₀ : ℕ} (hpP : p.Prime) (hqP : q.Prime) (hpq : p ≠ q) (hnpq : n = p * q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (hok : publicKeyOk n e = true) (hx₀ : x₀ < n)
    (hyStar : Nat.powMod x₀ e n = yStar) (hunit : Nat.gcd yStar n = 1) (tries : ℕ)
    (qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH) (S : ℕ)
    (hS : qH + 2 * qS ≤ S) :
    Pr{let z ← game (g3O n d) adv ⟨n, e⟩}[Good3 z] ≤
      Pr{let w ← simRun L n e yStar tries adv.main}[extract n e yStar w.1.2 w.2.1 = x₀ ∨
        noTries w.2] + qS * (2 * ((S : ℝ≥0∞) / 2 ^ (8 * L))) := by
  classical
  set δ : ℝ≥0∞ := (S : ℝ≥0∞) / 2 ^ (8 * L)
  have hn : 0 < n := by rw [hnpq]; exact Nat.mul_pos hpP.pos hqP.pos
  have hsize := Program.bits_le_of_publicKeyOk hok
  have hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x := fun x hx => by
    subst hnpq; exact powMod_powMod_of_rsa hpP hqP hpq hed hx
  have hnL := hn_of_bits hbits
  have h2n : 2 < n := two_lt_of_bits hn (by omega)
  have hinjY := repOk_of h2n (Program.odd_of_publicKeyOk hok) hinv hunit
  have hinj1 := repOk_of h2n (Program.odd_of_publicKeyOk hok) hinv (c := 1) (by simp)
  have hδ : δ ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  unfold game gameO
  rw [simulateQ_bind, StateT.run_bind, simRun_eq]
  have htail : ∀ (MS : List UInt8 × List UInt8) (s : St L),
      (simulateQ (g3O n d) (do
        let v ← liftL ((scheme L G).verify ⟨n, e⟩ MS.1 MS.2)
        let hM ← liftL (hashQuery MS.1)
        pure (MS.1, MS.2, v, hM))).run s =
      (simulateQ (hashEager (mgfBlocks L n)) (pssVerifyWith hq n e MS.1 MS.2 L)).run s >>= fun v =>
        (fun h => ((MS.1, MS.2, v.1, h.1), h.2)) <$> (hashEager (mgfBlocks L n) MS.1).run v.2 := by
    intro MS s
    rw [tail_eq n _ _ _ e MS]
    simp [simulateQ_bind, hq, map_bind]
  simp only [htail]
  let RelF : Out L × St L → (List UInt8 × List UInt8) × Table L × ℕ → Prop :=
    fun a b => noTries b.2 ∨ (Good3 a → extract n e yStar b.1.2 b.2.1 = x₀)
  refine ALe.prEvent_le (Rel := RelF) ?_ _ _ fun a b h hE => ?_
  swap
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (h hE)
  have hadv := ALe.sim (g3O n d) (redO (L := L) n e yStar) noTries badF (TRel n e yStar)
    St.maxCandidates (εO δ) gO3 S
    (fun t s₁ s₂ _ hR hS => ale_outer n e d yStar hL hbits hsize hn hinv hinjY hinj1 S t s₁ s₂ hR hS)
    (fun t s₁ s₂ _ hR z hz => (g3_supp n d hL hnL t s₁ hR.2 z hz).2)
    (fun t s hs => outer3_mono (mgfBlocks L n) n d t s hs)
    (fun t s hs => noTries_redO n e yStar t s hs) (adv.main ⟨n, e⟩) _ _
    (ebound_of_queryBound δ hδ _ hQ) St.init ([], tries)
    (by simp [badF, St.init])
    ⟨tabRel_init n e yStar, inv3_init (mgfBlocks L n)⟩ (by simp; omega)
  refine (ALe.bind_const (ε' := 0) hadv fun z hz w _ hzw => ?_).mono (fun _ _ h => h)
    (by rw [add_zero])
  have hmono_v : ∀ (oa : OracleComp (hashSpec L) Bool) (s : St L), badF s →
      ∀ v ∈ support ((simulateQ (hashEager (mgfBlocks L n)) oa).run s), badF v.2 :=
    fun oa s hs => Relational.forall_mem_support_simulateQ_run_of_bad _ badF
      (fun t s hs => hashEager_mono (mgfBlocks L n) t s hs) oa hs
  have hesc_v : ∀ (oa : OracleComp (hashSpec L) Bool) (T : Table L × ℕ), noTries T →
      ∀ v ∈ support ((simulateQ (hashImpl L n e yStar) oa).run T), noTries v.2 :=
    fun oa T hT => Relational.forall_mem_support_simulateQ_run_of_bad _ noTries
      (fun X T hT => noTries_hashImpl n e yStar X T hT) oa hT
  have hfinal_bad : ∀ (v : Bool × St L), badF v.2 → ∀ a ∈ support
      ((fun h => ((z.1.1, z.1.2, v.1, h.1), h.2)) <$> (hashEager (mgfBlocks L n) z.1.1).run v.2), ¬ Good3 a := by
    intro v hv a ha hG
    simp only [support_map, Set.mem_image] at ha
    obtain ⟨h, hh, rfl⟩ := ha
    have := hashEager_mono (mgfBlocks L n) _ _ hv h hh
    simp only [badF] at this
    simp [Good3, this] at hG
  by_cases hzb : badF z.2
  · refine ALe.of_left fun a ha b => Or.inr fun hG => absurd hG ?_
    simp only [mem_support_bind_iff] at ha
    obtain ⟨v, hv, ha⟩ := ha
    exact hfinal_bad v (hmono_v _ _ hzb v hv) a ha
  rcases hzw with hesc | hzw | ⟨hzw1, hzw2⟩
  · refine ALe.of_right fun b hb a => Or.inl ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    exact hesc_v _ _ hesc v hv
  · exact absurd hzw hzb
  have hw : w = (z.1, w.2) := Prod.ext hzw1.symm rfl
  rw [hw]
  have hver := ALe.sim (hashEager (mgfBlocks L n)) (hashImpl L n e yStar) noTries badF
    (TRel n e yStar) (fun _ => 0) (fun _ => 0) (gH (L := L) (mgfBlocks L n)) (3 * mgfBlocks L n + 2)
    (fun X s₁ s₂ _ hR _ => ale_hash hL hbits hsize hn hinjY X s₁ s₂ hR)
    (fun _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun X s hs => hashEager_mono (mgfBlocks L n) X s hs)
    (fun X T hT => noTries_hashImpl n e yStar X T hT) (pssVerifyWith hq n e z.1.1 z.1.2 L) _ _
    (ebound_verify hL n e z.1.1 z.1.2) z.2 w.2 hzb hzw2 (by omega)
  refine (ALe.bind_const (ε' := 0) hver fun v₁ hv₁ v₂ _ hv => ?_).mono (fun _ _ h => h)
    (by rw [add_zero])
  by_cases hvb : badF v₁.2
  · exact ALe.of_left fun a ha b => Or.inr fun hG => absurd hG (hfinal_bad v₁ hvb a ha)
  rcases hv with hesc | hv | ⟨hv1, hv2⟩
  · refine ALe.of_right fun b hb a => Or.inl ?_
    simp only [support_pure, Set.mem_singleton_iff] at hb
    subst hb; exact hesc
  · exact absurd hv hvb
  refine ALe.of_support fun a ha b hb => Or.inr fun hG => ?_
  simp only [support_pure, Set.mem_singleton_iff] at hb
  subst hb
  obtain ⟨-, -, hfacts, hcached⟩ := verify_facts hL n e z.1.1 z.1.2 z.2 hzw2.2 v₁ hv₁
  simp only [support_map, Set.mem_image] at ha
  obtain ⟨h, hh, rfl⟩ := ha
  obtain ⟨⟨hwin1, hwin2⟩, hncoll, -⟩ := hG
  simp only at hwin1 hwin2 hncoll
  obtain ⟨mH, hmH⟩ := Option.isSome_iff_exists.1 (hcached hwin1)
  rw [hashEager_run_some _ hmH] at hh
  simp only [support_pure, Set.mem_singleton_iff] at hh
  subst hh
  simp only
  exact extract_eq hL hbits hsize hpP hqP hpq hnpq hed hx₀ hyStar hv2.1 z.1.1 z.1.2
    (fun f hf => (hfacts f hf).symm.trans hwin1) hmH hwin2
    (fun ⟨q', hq', hne, heq⟩ => hncoll ⟨q', hq', hne, heq⟩)

end Game

end RsaPss.Proofs.Euf
