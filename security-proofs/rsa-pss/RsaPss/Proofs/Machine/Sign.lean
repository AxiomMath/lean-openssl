module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Machine.Sim
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.Prog
import all RsaPss.Proofs.Machine.Hash
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Euf.Program
import IntegerEncodingTheorems
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction Euf.Program

variable {L n e y : Nat}

theorem signImpl_run (M : List UInt8) (T : Table L) (t : Nat) :
    (signImpl L n e y M).run (T, t) = ($ᵗ Vector UInt8 L : ProbComp _) >>= fun salt =>
      (hashImpl L n e y M).run (T, t) >>= fun p =>
        Reduction.sampleRep n e 1 p.2.2 >>= fun q => match q with
          | (some (x, y'), t') => (fun hb => ((I2OSP(x, modulusLength n)).getD [],
              p.2.1 ++ [(List.replicate 8 0 ++ p.1.toList ++ salt.toList, hb.1, none)] ++
                mgfEntries hb.2, t')) <$> Reduction.program L n y' salt.toList
          | (none, t') => pure ([], p.2.1, t') := by
  simp only [signImpl, StateT.run_bind, OracleComp.liftM_run_StateT, bind_assoc, pure_bind,
    StateT.run_get]
  refine bind_congr fun salt => bind_congr fun p => bind_congr fun q => ?_
  rcases q with ⟨_ | ⟨x, y'⟩, t'⟩ <;>
    simp [StateT.run_bind, OracleComp.liftM_run_StateT, map_eq_bind_pure_comp]

def scratchS (r : Nat) : Bool := scratchH r || decide (130 ≤ r ∧ r < 200)

def signPost (n : Nat) (v : View) (p : List UInt8 × Table L × Nat) : View :=
  erase scratchS (Function.update (Function.update v.1 rOut (.bytes p.1)) rTries (.num p.2.2),
    Function.update (Function.update v.2 0 (p.2.1.map (enc L n))) 1 (p.2.1.filterMap (idx L n)))

def signRest : Stmt := block [
  copy 131 rOut,
  .op 132 .append [cZeros8, 131], .op 133 .append [132, 130],
  sampleRep c1 140,
  .ite 140 signEmbed (copy rOut cEmpty)]

theorem sign_split : Inverter.sign = .seq (.sampleBytes 130 cL) (.seq Inverter.hash signRest) :=
  rfl

theorem reads_signRest : ∀ r ∈ reads signRest, scratchH r = false := by decide

theorem writes_program_scratchS : ∀ r ∈ writes (Inverter.program 142 130 150), scratchS r = true := by
  decide

theorem writes_insertBlocks_scratchS : ∀ r ∈ writes (insertBlocks 150 151 180), scratchS r = true := by
  decide

theorem writes_sampleRep_scratchS : ∀ r ∈ writes (Inverter.sampleRep c1 140), scratchS r = true ∨ r = rTries := by
  decide

theorem scratchS_false {r : Nat} (h : scratchS r = false) : r < 40 ∨ (100 ≤ r ∧ r < 130) ∨ 200 ≤ r := by
  by_contra hc
  simp only [not_or, not_lt, not_and, not_le] at hc
  simp only [scratchS, scratchH, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and,
    not_lt] at h
  omega

structure AgreeS (v w : View) : Prop where
  regs : ∀ r, scratchS r = false → r ≠ rOut → r ≠ rTries → w.1 r = v.1 r
  tabs : ∀ i, i ≠ 0 → i ≠ 1 → w.2 i = v.2 i

theorem signEmbed_spec {v a : View} {T₁ : Table L} {t' x y' : Nat} {salt M' : List UInt8}
    (hC : Consts L n e y a.1) (hA : AgreeS v a) (h0 : a.2 0 = T₁.map (enc L n))
    (h1 : a.2 1 = T₁.filterMap (idx L n)) (ht : a.1 rTries = .num t')
    (hx : (a.1 141).toNat = x) (hy : (a.1 142).toNat = y') (hs : a.1 130 = .bytes salt)
    (hM' : a.1 133 = .bytes M') :
    erase scratchS <$> execR signEmbed a =ᵈ
      (fun hb => signPost n v ((I2OSP(x, modulusLength n)).getD [],
        T₁ ++ [(M', hb.1, none)] ++ mgfEntries hb.2, t')) <$> Reduction.program L n y' salt := by
  simp only [signEmbed]
  mach_simp
  rw [map_bind]
  refine (bind_proj (fun a : View => (a.1 150, a.1 151))
    (evalDistEq_of_eq (program_spec (Or.inr ⟨rfl, rfl, rfl⟩) hC hy hs))
    (G := fun q => pure (signPost n v ((I2OSP(x, modulusLength n)).getD [],
      T₁ ++ [(M', decH q.1, none)] ++ mgfEntries (blocksOf n (decH q.1) q.2), t'))) ?_).trans ?_
  · intro b hb hpb
    simp only [support_map, Set.mem_image] at hpb
    obtain ⟨u, -, hu⟩ := hpb
    simp only [Prod.mk.injEq] at hu
    obtain ⟨h150, h151⟩ := hu
    have hfr := execR_frame _ _ _ hb
    have hnot : ∀ r, scratchS r = false → r ∉ writes (Inverter.program 142 130 150) :=
      fun r hr hm => by simp [writes_program_scratchS r hm] at hr
    have hCb : Consts L n e y b.1 :=
      hC.of_eq fun r hr => hfr.1 r (hnot r (by revert r hr; decide))
    have hbt : b.2 = a.2 := by
      funext i; exact hfr.2 i (by simp [inserts, Inverter.program, block])
    have hb7 : b.1 rTries = .num t' := by rw [hfr.1 _ (by decide)]; exact ht
    have hb141 : (b.1 141).toNat = x := by rw [hfr.1 _ (by decide)]; exact hx
    have hb133 : b.1 133 = .bytes M' := by rw [hfr.1 _ (by decide)]; exact hM'
    simp only []
    rw [insertBlocks_eq (L := L) (n := n) (e := e) (y := y) (h := 150) (m := 151) (b := 180)
      (Or.inr ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList) (mk := pMask L n y' salt u)]
    rotate_left
    · simpa [constRegs] using hCb
    · simp [← h150]
    · simp [← h151]
    simp only [map_pure]
    refine evalDistEq_of_eq (congrArg pure (erase_eq_of (fun r hr => ?_) ?_))
    · simp only []
      by_cases h4 : r = 4
      · subst h4
        rw [Function.update_self, insertBlocks_reg (L := L) (n := n) (e := e) (y := y)
          (h := 150) (m := 151) (b := 180) (Or.inr ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' salt u) (r := 141) (hrw := by decide),
          insertBlocks_reg (L := L) (n := n) (e := e) (y := y)
          (h := 150) (m := 151) (b := 180) (Or.inr ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' salt u) (r := 13) (hrw := by decide)]
        · simp [hb141, hCb.hK, signPost]
        all_goals first | simpa [constRegs] using hCb | simp [← h150, ← h151]
      · rw [Function.update_of_ne h4, insertBlocks_reg (L := L) (n := n) (e := e) (y := y)
          (h := 150) (m := 151) (b := 180) (Or.inr ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' salt u)
          (hrw := fun hm => by simp [writes_insertBlocks_scratchS r hm] at hr)]
        · have hr' := scratchS_false hr
          simp only [Function.update_apply]
          split_ifs <;> (try (exfalso; omega)) <;> subst_vars
          · rw [hfr.1 _ (by decide)]; exact ht
          · rw [hfr.1 _ (hnot _ hr)]; exact hA.regs _ hr h4 ‹_›
        all_goals first | simpa [constRegs] using hCb | simp [← h150, ← h151]
    · rw [insertBlocks_tabs (L := L) (n := n) (e := e) (y := y) (h := 150) (m := 151) (b := 180)
          (Or.inr ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList) (mk := pMask L n y' salt u)]
      · simp only [hbt, ← h150, ← h151, hb133, hCb.hByte0, toBytes_bytes, decH, ofFn_getD_toList,
          decodeH_toList]
        funext i
        simp only [Function.update_apply]
        by_cases hi0 : i = 0
        · subst hi0
          simp [h0, mgfEntries_enc, enc]
        · by_cases hi1 : i = 1
          · subst hi1
            simp only [Function.update_self, h1, List.filterMap_append, mgfEntries_idx]
            simp [idx]
          · simp [hi0, hi1, hA.tabs i hi0 hi1]
      all_goals first | simpa [constRegs] using hCb | simp [← h150, ← h151]
  · refine evalDistEq_of_eq ?_
    simp only [Reduction.program, sampleList, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, decH, toBytes_bytes, decodeH_toList]
    refine bind_congr fun u => ?_
    simp only [ofFn_getD_toList, programWith_eq]
    rfl

theorem signRest_spec (hn : 0 < n) {v w : View} {T₁ : Table L} {t₁ : Nat}
    (hG : Good L n e y w T₁ t₁) (hA : AgreeS v w) {mHash salt : Vector UInt8 L}
    (hmh : w.1 rOut = .bytes mHash.toList) (hs : w.1 130 = .bytes salt.toList) :
    erase scratchS <$> execR signRest w =ᵈ signPost n v <$>
      (Reduction.sampleRep n e 1 t₁ >>= fun q => match q with
        | (some (x, y'), t') => (fun hb => ((I2OSP(x, modulusLength n)).getD [],
            T₁ ++ [(List.replicate 8 0 ++ mHash.toList ++ salt.toList, hb.1, none)] ++
              mgfEntries hb.2, t')) <$> Reduction.program L n y' salt.toList
        | (none, t') => pure ([], T₁, t')) := by
  have hC := hG.consts
  simp only [signRest]
  mach_simp
  simp only [hmh, hC.hEmpty, hC.hZeros8, hs, toBytes_bytes, List.append_nil]
  generalize hW₃ : ((Function.update (Function.update (Function.update w.1 131 (_ : Val)) 132
    (_ : Val)) 133 (_ : Val) : Nat → Val), w.2) = W₃
  have hC₃ : Consts L n e y W₃.1 := by rw [← hW₃]; simpa [constRegs] using hC
  have ht₃ : W₃.1 rTries = .num t₁ := by rw [← hW₃]; simpa using hG.tries
  rw [map_bind, map_bind]
  refine (bind_proj (fun a : View => (candOf 140 a.1, a.1 rTries))
    (evalDistEq_of_eq (sampleRep_spec hn (Or.inr ⟨rfl, rfl, rfl⟩) hC₃ hC₃.h1 ht₃))
    (G := fun q => signPost n v <$> match (q.1, q.2.toNat) with
      | (some (x, y'), t') => (fun hb => ((I2OSP(x, modulusLength n)).getD [],
          T₁ ++ [(List.replicate 8 0 ++ mHash.toList ++ salt.toList, hb.1, none)] ++
            mgfEntries hb.2, t')) <$> Reduction.program L n y' salt.toList
      | (none, t') => pure ([], T₁, t')) ?_).trans ?_
  · intro a ha hpa
    simp only [support_map, Set.mem_image] at hpa
    obtain ⟨p, hp, hpa⟩ := hpa
    simp only [Prod.mk.injEq] at hpa
    obtain ⟨hc, h7⟩ := hpa
    have hfr := execR_frame _ _ _ ha
    have hnot : ∀ r, scratchS r = false → r ≠ rTries → r ∉ writes (Inverter.sampleRep c1 140) :=
      fun r hr ht hm => by
        rcases writes_sampleRep_scratchS r hm with h | h
        · simp [h] at hr
        · exact ht h
    have hat : a.2 = w.2 := by
      funext i; rw [hfr.2 i (by simp [inserts, Inverter.sampleRep, block, lit]), ← hW₃]
    have hCa : Consts L n e y a.1 :=
      hC₃.of_eq fun r hr => hfr.1 r (hnot r (by revert r hr; decide) (by revert r hr; decide))
    have hAa : AgreeS v a := ⟨fun r hr h4 h7' => by
        rw [hfr.1 r (hnot r hr h7'), ← hW₃]
        have := scratchS_false hr
        simp only [Function.update_apply]
        split_ifs <;> (try (exfalso; omega))
        exact hA.regs r hr h4 h7',
      fun i h0 h1 => by rw [hat]; exact hA.tabs i h0 h1⟩
    simp only [← hc, ← h7, toNat_num]
    rcases hp1 : p with ⟨_ | ⟨x, y'⟩, t'⟩
    · have ha140 : a.1 140 = .num 0 := by
        rw [hp1] at hc; simp only [candOf] at hc; split at hc
        · simp at hc
        · exact not_not.1 ‹_›
      simp only [ha140, ne_eq, not_true_eq_false, if_false, map_pure]
      refine evalDistEq_of_eq (congrArg pure (erase_eq_of (fun r hr => ?_) ?_))
      · simp only [Function.update_apply, hCa.hEmpty, toBytes_bytes, List.append_nil]
        by_cases h4 : r = 4
        · subst h4; simp
        · by_cases h7' : r = rTries
          · subst h7'; simp [← h7, hp1]
          · simp only [h4, h7', if_false]; exact hAa.regs r hr h4 h7'
      · funext i
        simp only [Function.update_apply, hat]
        by_cases hi0 : i = 0
        · subst hi0; simp [hG.tab0]
        · by_cases hi1 : i = 1
          · subst hi1; simp [hG.tab1]
          · simp [hi0, hi1, hA.tabs i hi0 hi1]
    · have ha140 : a.1 140 ≠ .num 0 := by
        rw [hp1] at hc; simp only [candOf] at hc; split at hc
        · assumption
        · simp at hc
      have hxy : (a.1 141).toNat = x ∧ (a.1 142).toNat = y' := by
        rw [hp1] at hc; simp only [candOf, ha140, ne_eq, not_false_eq_true, if_true,
          Option.some.injEq, Prod.mk.injEq] at hc
        exact ⟨hc.1.symm, hc.2.symm⟩
      have h130 : a.1 130 = .bytes salt.toList := by
        rw [hfr.1 _ (by decide), ← hW₃]; simpa using hs
      have h133 : a.1 133 = .bytes (List.replicate 8 0 ++ mHash.toList ++ salt.toList) := by
        rw [hfr.1 _ (by decide), ← hW₃]; simp
      simp only [ha140, ne_eq, not_false_eq_true, if_true, Functor.map_map]
      exact signEmbed_spec hCa hAa (by rw [hat]; exact hG.tab0) (by rw [hat]; exact hG.tab1)
        (by rw [← h7, hp1]) hxy.1 hxy.2 h130 h133
  · simp only [map_bind, bind_map_left, toNat_num]
    exact .rfl

theorem sign_spec (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {M : List UInt8} (hM : v.1 rIn = .bytes M) :
    erase scratchS <$> execR sign v =ᵈ signPost n v <$> (signImpl L n e y M).run (T, t) := by
  rw [signImpl_run, sign_split]
  simp only [execR, hG.consts.hL, toNat_num]
  simp only [sampleList, Functor.map_map, bind_map_left, map_bind, upd]
  refine evalDistEq_bind_of_support _ fun salt _ => ?_
  have hG₁ := hG.update_reg (d := 130) (by decide) (by decide) (.bytes salt.toList)
  have hM₁ : (Function.update v.1 130 (Val.bytes salt.toList), v.2).1 rIn = .bytes M := by
    simpa using hM
  have hni : ∀ x, erase scratchS <$> execR signRest x =
      erase scratchS <$> execR signRest (erase scratchH x) := fun x => by
    have h := congrArg (fun m => erase scratchS <$> m) (execR_erase' reads_signRest x)
    simp only [Functor.map_map] at h
    have hc : ∀ a, erase scratchS (erase scratchH a) = erase scratchS a :=
      erase_erase_of_le fun r hr => by simp [scratchS, hr]
    simpa only [hc] using h
  refine (bind_proj (erase scratchH) (hash_spec hn hG₁ hM₁)
    (G := fun x => erase scratchS <$> execR signRest x)
    (fun a _ _ => evalDistEq_of_eq (hni a))).trans ?_
  rw [bind_map_left]
  refine evalDistEq_bind_of_support _ fun p hp => ?_
  have hGp := hash_good hn hG₁ hp
  refine (signRest_spec hn hGp (v := v) (mHash := p.1) (salt := salt)
    ⟨fun r hr h4 h7 => ?_, fun i h0 h1 => ?_⟩ ?_ ?_).trans (evalDistEq_of_eq (map_bind _ _ _))
  · have h1 : scratchH r = false := by simp [scratchS, scratchH] at hr ⊢; omega
    have h130 : r ≠ 130 := fun h => by subst h; simp [scratchS] at hr
    simp [hashPost, erase, h1, Function.update_of_ne h4, Function.update_of_ne h7,
      Function.update_of_ne h130]
  · simp [hashPost, erase, Function.update_of_ne h0, Function.update_of_ne h1]
  · simp [hashPost, erase, scratchH]
  · simp [hashPost, erase, scratchH]

theorem signImpl_small (hn : 0 < n) {T : Table L} (hT : Small n T) {M : List UInt8} {t : Nat}
    {p : List UInt8 × Table L × Nat} (hp : p ∈ support ((signImpl L n e y M).run (T, t))) :
    Small n p.2.1 := by
  rw [signImpl_run] at hp
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hp
  obtain ⟨salt, -, q, hq, r, -, hp⟩ := hp
  have hT' := hashImpl_small hn hT hq
  rcases r with ⟨_ | ⟨x, y'⟩, t'⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hT'
  · simp only [support_map, Set.mem_image] at hp
    obtain ⟨hb, -, rfl⟩ := hp
    refine small_mgfEntries (T := q.2.1 ++ [_]) (fun X h x y' hm => ?_) _
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hT' X h x y' hm
    · simp at hm

theorem sign_good (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {M : List UInt8} {p : List UInt8 × Table L × Nat}
    (hp : p ∈ support ((signImpl L n e y M).run (T, t))) :
    Good L n e y (signPost n v p) p.2.1 p.2.2 where
  consts := hG.consts.of_eq fun r hr => by
    have h1 : scratchS r = false := by revert r hr; decide
    have h2 : r ≠ rTries := by revert r hr; decide
    have h3 : r ≠ rOut := by revert r hr; decide
    simp [signPost, erase, h1, Function.update_of_ne h2, Function.update_of_ne h3]
  tries := by simp [signPost, erase, scratchS, scratchH]
  tab0 := by simp [signPost, erase]
  tab1 := by simp [signPost, erase]
  small := signImpl_small hn hG.small hp

end RsaPss.Proofs.Mach
