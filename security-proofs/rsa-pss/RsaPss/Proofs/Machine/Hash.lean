module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Machine.Sim
import all RsaPss.Proofs.Machine.Prog
import all RsaPss.Proofs.Euf.Program
import all RsaPss.Proofs.Machine.Inv
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all RsaPss.Proofs.Euf.Sample
import all RsaVerify
import all CeilDiv

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction Euf.Program

variable {L n e y : Nat}

theorem lt_bits_iff (hn : 0 < n) (y' : Nat) : bits y' < bits n ↔ y' < 2 ^ (bits n - 1) := by
  have h1 : 1 ≤ bits n := by
    have := (bits_le_iff n 0).not.2 (by simp; omega)
    omega
  rw [← bits_le_iff]; omega

theorem valid_flag (hn : 0 < n) (y' : Nat) :
    (if y' < 2 ^ (bits n - 1) then 1 else 0) * (if y' % 256 = 188 then 1 else 0) =
      if validRep n y' then 1 else 0 := by
  have := lt_bits_iff hn y'
  by_cases h1 : y' < 2 ^ (bits n - 1) <;> by_cases h2 : y' % 256 = 188 <;>
    simp [validRep, h1, h2, this]

def candOf (b : Nat) (r : Nat → Val) : Option (Nat × Nat) :=
  if r b ≠ .num 0 then some ((r (b + 1)).toNat, (r (b + 2)).toNat) else none

theorem bind_sampleNat {α : Type} (m : Nat) (f : Nat → ProbComp α) :
    ($[0..m - 1] >>= fun x => f x.val) = sampleNat m >>= f := by
  simp [sampleNat]

theorem flipx_eq (hn : 0 < n) (x : Nat) :
    (if n - x < n then 1 else 0) * (n - x) = (n - x) % n := by
  by_cases h : n - x < n
  · rw [if_pos h, Nat.one_mul, Nat.mod_eq_of_lt h]
  · rw [if_neg h, Nat.zero_mul, show n - x = n by omega, Nat.mod_self]

theorem ite_pure' {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then (pure a : ProbComp α) else pure b) = pure (if p then a else b) := by
  split <;> rfl

def cand (n e cv x : Nat) : Nat := cv * Nat.powMod x e n % n

theorem sampleRep_succ (n e cv k : Nat) :
    Reduction.sampleRep n e cv (k + 1) = sampleNat n >>= fun x =>
      if validRep n (cand n e cv x) then pure (some (x, cand n e cv x), k)
      else if validRep n (n - cand n e cv x) then pure (some ((n - x) % n, n - cand n e cv x), k)
      else Reduction.sampleRep n e cv k := by
  simp [Reduction.sampleRep, sampleNat, cand]; rfl

theorem loop_spec {n e cv : Nat} (P : Nat → View → Prop) (cond : Nat)
    (out : View → Option (Nat × Nat) × Val) (body : View → ProbComp View)
    (h0 : ∀ w, P 0 w → out w = (none, .num 0)) (hc : ∀ k w, P (k + 1) w → w.1 cond ≠ .num 0)
    (hb : ∀ k w, P (k + 1) w → ∃ f : Nat → View, body w = f <$> sampleNat n ∧ ∀ x,
      (validRep n (cand n e cv x) = true → (f x).1 cond = .num 0 ∧
        out (f x) = (some (x, cand n e cv x), .num k)) ∧
      (validRep n (cand n e cv x) = false → validRep n (n - cand n e cv x) = true →
        (f x).1 cond = .num 0 ∧ out (f x) = (some ((n - x) % n, n - cand n e cv x), .num k)) ∧
      (validRep n (cand n e cv x) = false → validRep n (n - cand n e cv x) = false →
        P k (f x))) :
    ∀ k w, P k w → out <$> loopR cond body k w =
      (fun p => (p.1, Val.num p.2)) <$> Reduction.sampleRep n e cv k
  | 0, w, h => by simp [loopR_zero, h0 w h, Reduction.sampleRep]
  | k + 1, w, h => by
    obtain ⟨f, hf, hx⟩ := hb k w h
    rw [loopR_succ, if_pos (hc k w h), hf, sampleRep_succ, map_bind, map_bind, bind_map_left]
    refine bind_congr fun x => ?_
    obtain ⟨hx1, hx2, hx3⟩ := hx x
    cases h1 : validRep n (cand n e cv x)
    · cases h2 : validRep n (n - cand n e cv x)
      · simp only [Bool.false_eq_true, if_false]
        exact loop_spec P cond out body h0 hc hb k _ (hx3 h1 h2)
      · have := hx2 h1 h2
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [loopR_stop this.1, map_pure, map_pure, this.2]
    · have := hx1 h1
      simp only [if_true]
      rw [loopR_stop this.1, map_pure, map_pure, this.2]

set_option maxHeartbeats 4000000 in
theorem sampleRep_spec (hn : 0 < n) {c b : Nat} {cv t : Nat}
    (hcb : c = rY ∧ b = 50 ∨ c = c1 ∧ b = 140 ∧ cv = 1) {v : View} (hC : Consts L n e y v.1) (hc : v.1 c = .num cv)
    (ht : v.1 rTries = .num t) :
    (fun v' => (candOf b v'.1, v'.1 rTries)) <$> execR (sampleRep c b) v =
      (fun p => (p.1, Val.num p.2)) <$> Reduction.sampleRep n e cv t := by
  have hl := loop_spec (n := n) (e := e) (cv := cv)
    (fun k w => Consts L n e y w.1 ∧ w.1 c = .num cv ∧ w.1 rTries = .num k ∧ w.1 b = .num 0 ∧
      w.1 (b + 3) = .num 1) (b + 3) (fun w => (candOf b w.1, w.1 rTries))
    (execR (block [
      .sample (b + 1) rN,
      .op (b + 2) .mulPowMod [c, b + 1, rE, rN],
      .op (b + 6) .lt [b + 2, cTop],
      .op (b + 7) .mod [b + 2, c256],
      .op (b + 8) .eq [b + 7, cBC],
      .op b .mul [b + 6, b + 8],
      .ite b .skip (block [
        .op (b + 2) .sub [rN, b + 2],
        .op (b + 6) .lt [b + 2, cTop],
        .op (b + 7) .mod [b + 2, c256],
        .op (b + 8) .eq [b + 7, cBC],
        .op b .mul [b + 6, b + 8],
        .op (b + 4) .sub [rN, b + 1],
        .op (b + 8) .lt [b + 4, rN],
        .op (b + 1) .mul [b + 8, b + 4]]),
      .op rTries .sub [rTries, c1],
      .op (b + 3) .eq [b, c0]]))
    (fun _ ⟨_, _, hk, hb, _⟩ => by simp [candOf, hb, hk, toNat_num])
    (fun _ _ ⟨_, _, _, _, h3⟩ => by simp [h3])
  refine Eq.trans ?_ (hl ?hb t (upd (upd v b (.num 0)) (b + 3) (.num 1)) ⟨?_, ?_, ?_, ?_, ?_⟩)
  case hb =>
    rintro k w ⟨hCw, hcw, hk, -, -⟩
    clear hl
    rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · apply Exists.intro
      constructor
      · mach_simp
        simp only [hCw.hn, hCw.he, hCw.hTop, hCw.h256, hCw.hBC, hCw.h0, hCw.h1, hcw, hk,
          toNat_num, ite_pure', map_pure, bind_pure_comp]
        rfl
      · intro x
        have hn0 : n ≠ 0 := by omega
        refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
        · simp only [cand] at h1 ⊢
          try simp only [cand] at h2
          mach_simp
          try simp only [ite_pure', map_pure, bind_pure_comp]
          simp only [hn0, if_false, Val.num.injEq, valid_flag hn, flipx_eq hn, h1, if_true,
            Bool.false_eq_true]
          try simp only [h2, if_true, if_false, Bool.false_eq_true]
          simp_all [candOf, constRegs, hCw.h0, hCw.h1]
  all_goals rcases hcb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals first
    | (simp only [Inverter.sampleRep]; mach_simp; simp only [hC.h0, ht, toNat_num]; done)
    | (simp [upd, Function.update_apply, constRegs, hC, hc, ht]; done)

theorem hashImpl_run (X : List UInt8) (T : Table L) (t : Nat) :
    (hashImpl L n e y X).run (T, t) =
      match lookup T X with
      | some h => pure (h, T, t)
      | none => (if isMPrime L X then Reduction.sampleRep n e y t else pure (none, t)) >>=
        fun p => match p.1 with
          | some (x, y') => (fun hb => (hb.1, T ++ [(X, hb.1, some (x, y'))] ++ mgfEntries hb.2,
              p.2)) <$> program L n y' (X.drop (L + 8))
          | none => (fun h => (h, T ++ [(X, h, none)], p.2)) <$> ($ᵗ Vector UInt8 L : ProbComp _) := by
  simp only [hashImpl, StateT.run_bind, StateT.run_get, pure_bind]
  rcases lookup T X with _ | h
  · simp only [Option.elim]
    simp
    refine bind_congr fun p => ?_
    rcases p with ⟨_ | ⟨x, y'⟩, t'⟩ <;> simp [OracleComp.liftM_run_StateT]
  · simp

def scratchH (r : Nat) : Bool := decide (40 ≤ r ∧ r < 100)

def hashPost (n : Nat) (v : View) (p : Vector UInt8 L × Table L × Nat) : View :=
  erase scratchH (Function.update (Function.update v.1 rOut (.bytes p.1.toList)) rTries (.num p.2.2),
    Function.update (Function.update v.2 0 (p.2.1.map (enc L n))) 1 (p.2.1.filterMap (idx L n)))

structure Agree (v w : View) : Prop where
  regs : ∀ r, scratchH r = false → r ≠ rTries → w.1 r = v.1 r
  tabs : w.2 = v.2

theorem Agree.consts {v w : View} (h : Agree v w) (hC : Consts L n e y v.1) :
    Consts L n e y w.1 :=
  hC.of_eq fun r hr => h.regs r (by revert r hr; decide) (by revert r hr; decide)

theorem Agree.refl (v : View) : Agree v v := ⟨fun _ _ _ => rfl, rfl⟩

theorem Agree.update {v w : View} (h : Agree v w) {d : Nat} (hd : scratchH d = true) (x : Val) :
    Agree v (Function.update w.1 d x, w.2) :=
  ⟨fun r hr ht => by
    show Function.update w.1 d x r = v.1 r
    rw [Function.update_of_ne (fun h' => by subst h'; simp [hd] at hr)]; exact h.regs r hr ht,
    h.tabs⟩

theorem erase_eq_of {S : Nat → Bool} {a b : View} (h1 : ∀ r, S r = false → a.1 r = b.1 r)
    (h2 : a.2 = b.2) : erase S a = erase S b := by
  refine Prod.ext (funext fun r => ?_) h2
  simp only [erase]
  cases hr : S r
  · simp [h1 r hr]
  · rfl

theorem decodeH_toList (h : Vector UInt8 L) :
    (Vector.ofFn fun i : Fin L => (Val.bytes h.toList).toBytes.getD i 0) = h := by
  ext i hi; simp [List.getD_eq_getElem?_getD, hi]

@[simp] theorem enc_fst (p : List UInt8 × Vector UInt8 L × Option (Nat × Nat)) :
    (enc L n p).1 = p.1 := by
  obtain ⟨X, h, _ | _⟩ := p <;> rfl

theorem find?_enc (T : Table L) (X : List UInt8) :
    (T.map (enc L n)).find? (·.1 = X) =
      (T.find? fun (input, _, _) => input = X).map (enc L n) := by
  rw [List.find?_map]
  congr 2
  funext ⟨X', h, o⟩
  cases o <;> rfl

theorem ofFn_getD_toList (h : Vector UInt8 L) :
    (Vector.ofFn fun i : Fin L => h.toList.getD i 0) = h := decodeH_toList h

theorem findVal_enc_none {T : Table L} {X : List UInt8} (h : lookup T X = none) :
    findVal (T.map (enc L n)) X = .num 0 := by
  simp only [lookup, Option.map_eq_none_iff] at h
  simp [findVal, h]

theorem findVal_enc_some {T : Table L} {X : List UInt8} {d : Vector UInt8 L}
    (h : lookup T X = some d) :
    ∃ rest, findVal (T.map (enc L n)) X = .bytes (d.toList ++ rest) := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨X', d', o⟩, hf, rfl⟩ := h
  simp only [findVal, find?_enc, hf, Option.map_some, Option.elim_some]
  cases o with
  | none => exact ⟨[0], rfl⟩
  | some p => exact ⟨[1] ++ bytesOf n p.1 ++ bytesOf n p.2, by simp [enc]⟩

theorem sampleRep_support_lt (hn : 0 < n) {c : Nat} :
    ∀ (t : Nat) {x y' t' : Nat}, (some (x, y'), t') ∈ support (Reduction.sampleRep n e c t) →
      x < n ∧ y' < n
  | 0, _, _, _, h => by simp [Reduction.sampleRep] at h
  | t + 1, x, y', t', h => by
    simp only [Reduction.sampleRep, support_bind, Set.mem_iUnion, exists_prop] at h
    obtain ⟨z, -, hz⟩ := h
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hz
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hz
      exact ⟨by have := z.isLt; omega, Nat.mod_lt _ hn⟩
    · split at hz
      · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hz
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hz
        exact ⟨Nat.mod_lt _ hn, RsaPss.Proofs.Euf.validRep_lt hn ‹_›⟩
      · exact sampleRep_support_lt hn t hz

def decH (a : Val) : Vector UInt8 L := Vector.ofFn fun i => a.toBytes.getD i 0

def blocksOf (n : Nat) (h : Vector UInt8 L) (m : Val) : List (List UInt8 × Vector UInt8 L) :=
  (List.range (mgfBlocks L n)).map fun c =>
    (h.toList ++ (i2osp c 4).getD [], Vector.ofFn fun i : Fin L => m.toBytes.getD (c * L + i) 0)

theorem mgfEntries_enc (h : Vector UInt8 L) (mk : List UInt8) :
    (mgfEntries (blocksOf n h (.bytes mk))).map (enc L n) =
      (List.range (mgfBlocks L n)).map (blockEntry L h.toList mk) := by
  simp only [mgfEntries, blocksOf, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, enc, blockEntry, toBytes_bytes]
  rw [toList_ofFn_getD]

theorem mgfEntries_idx (bs : List (List UInt8 × Vector UInt8 L)) :
    (mgfEntries bs).filterMap (idx L n) = [] := by
  simp [mgfEntries, List.filterMap_map, idx]

theorem writes_program_scratch : ∀ r ∈ writes (Inverter.program 52 60 70), scratchH r = true := by
  decide

theorem writes_insertBlocks_scratch : ∀ r ∈ writes (insertBlocks 70 71 90), scratchH r = true := by
  decide

theorem scratchH_false {r : Nat} (h : scratchH r = false) : r < 40 ∨ 100 ≤ r := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  simp [scratchH, hc.1, hc.2] at h

theorem not_mem_of_scratch {l : List Nat} (hl : ∀ r ∈ l, scratchH r = true) {r : Nat}
    (hr : scratchH r = false) : r ∉ l := fun h => by simp [hl r h] at hr

theorem hashFresh_spec {v w : View} {T : Table L} {t t' : Nat} (hG : Good L n e y v T t)
    {X : List UInt8} (hX : v.1 rIn = .bytes X) (hw : Agree v w) (ht : w.1 rTries = .num t') :
    erase scratchH <$> execR hashFresh w =
      (fun h => hashPost n v (h, T ++ [(X, h, none)], t')) <$> ($ᵗ Vector UInt8 L : ProbComp _) := by
  have hC := hw.consts hG.consts
  have hXw : w.1 rIn = .bytes X := (hw.regs rIn rfl (by decide)).trans hX
  simp only [Inverter.hashFresh]
  mach_simp
  simp only [hC.hL, toNat_num]
  simp only [hC.hByte0, hC.hEmpty, hXw, hw.tabs, hG.tab0, toBytes_bytes, sampleList,
    Functor.map_map]
  congr 1; funext h
  refine erase_eq_of (fun r hr => ?_) ?_
  · simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all [scratchH, hw.regs]
  · funext i
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all [← hG.tab1, enc, idx]

theorem hashEmbed_spec {v w : View} {T : Table L} {t t' x y' : Nat} (hG : Good L n e y v T t)
    {X : List UInt8} (hX : v.1 rIn = .bytes X) (hw : Agree v w) (ht : w.1 rTries = .num t')
    (hx : (w.1 51).toNat = x) (hy : (w.1 52).toNat = y') (hxn : x < n) (hyn : y' < n) :
    erase scratchH <$> execR hashEmbed w =ᵈ
      (fun hb => hashPost n v (hb.1, T ++ [(X, hb.1, some (x, y'))] ++ mgfEntries hb.2, t')) <$>
        Reduction.program L n y' (X.drop (L + 8)) := by
  have hC := hw.consts hG.consts
  have hXw : w.1 rIn = .bytes X := (hw.regs rIn rfl (by decide)).trans hX
  simp only [Inverter.hashEmbed]
  mach_simp
  simp only [hC.hL8, hXw, toNat_num, toBytes_bytes]
  generalize hW₃ : (Function.update w.1 60 (Val.bytes (List.drop (L + 8) X)), w.2) = W₃
  have hC₃ : Consts L n e y W₃.1 := by rw [← hW₃]; simpa [constRegs] using hC
  have hy₃ : (W₃.1 52).toNat = y' := by rw [← hW₃]; simpa using hy
  have hs₃ : W₃.1 60 = .bytes (X.drop (L + 8)) := by rw [← hW₃]; simp
  rw [map_bind]
  refine (bind_proj (fun a : View => (a.1 70, a.1 71))
    (evalDistEq_of_eq (program_spec (Or.inl ⟨rfl, rfl, rfl⟩) hC₃ hy₃ hs₃))
    (G := fun q => pure (hashPost n v (decH q.1, T ++ [(X, decH q.1, some (x, y'))] ++
      mgfEntries (blocksOf n (decH q.1) q.2), t'))) ?_).trans ?_
  · intro a ha hpa
    simp only [support_map, Set.mem_image] at hpa
    obtain ⟨u, -, hu⟩ := hpa
    simp only [Prod.mk.injEq] at hu
    obtain ⟨h70, h71⟩ := hu
    have hfr := execR_frame _ _ _ ha
    have hCa : Consts L n e y a.1 :=
      hC₃.of_eq fun r hr => hfr.1 r (not_mem_of_scratch writes_program_scratch
        (by revert r hr; decide))
    have ha7 : a.1 rTries = .num t' := by
      rw [hfr.1 _ (by decide), ← hW₃]; simpa using ht
    have har : ∀ r, scratchH r = false → r ≠ rTries → a.1 r = v.1 r := fun r hr ht' => by
      rw [hfr.1 r (not_mem_of_scratch writes_program_scratch hr), ← hW₃]
      have : r ≠ 60 := fun h => by subst h; simp [scratchH] at hr
      simp only [Function.update_of_ne this]
      exact hw.regs r hr ht'
    have hat : a.2 = v.2 := by
      funext i; rw [hfr.2 i (by simp [inserts, Inverter.program, block]), ← hW₃, hw.tabs]
    simp only []
    rw [insertBlocks_eq (L := L) (n := n) (e := e) (y := y) (h := 70) (m := 71) (b := 90)
      (Or.inl ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
      (mk := pMask L n y' (X.drop (L + 8)) u)]
    rotate_left
    · simpa [constRegs] using hCa
    · simp [← h70]
    · simp [← h71]
    have ha51 : (a.1 51).toNat = x := by
      rw [hfr.1 _ (by decide), ← hW₃]; simpa using hx
    have ha3 : a.1 rIn = .bytes X := (har rIn rfl (by decide)).trans hX
    simp only [map_pure]
    refine evalDistEq_of_eq (congrArg pure (erase_eq_of (fun r hr => ?_) ?_))
    · simp only []
      rw [insertBlocks_reg (L := L) (n := n) (e := e) (y := y) (h := 70) (m := 71) (b := 90)
          (Or.inl ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' (X.drop (L + 8)) u) (r := 70) (hrw := by decide),
        insertBlocks_reg (L := L) (n := n) (e := e) (y := y) (h := 70) (m := 71) (b := 90)
          (Or.inl ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' (X.drop (L + 8)) u) (r := 32) (hrw := by decide)]
      · by_cases h4 : r = 4
        · subst h4
          simp [← h70, hCa.hEmpty, hashPost, decH, decodeH_toList]
        · rw [Function.update_of_ne h4, insertBlocks_reg (L := L) (n := n) (e := e) (y := y)
            (h := 70) (m := 71) (b := 90) (Or.inl ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
            (mk := pMask L n y' (X.drop (L + 8)) u)
            (hrw := not_mem_of_scratch writes_insertBlocks_scratch hr)]
          · have hr' := scratchH_false hr
            simp only [Function.update_apply]
            split_ifs <;> (try (exfalso; omega)) <;> subst_vars <;>
              first | exact ha7 | exact har _ hr ‹_›
          all_goals first | simpa [constRegs] using hCa | simp [← h70, ← h71]
      all_goals first | simpa [constRegs] using hCa | simp [← h70, ← h71]
    · rw [insertBlocks_tabs (L := L) (n := n) (e := e) (y := y) (h := 70) (m := 71) (b := 90)
          (Or.inl ⟨rfl, rfl, rfl⟩) (hb := (pH L n y').toList)
          (mk := pMask L n y' (X.drop (L + 8)) u)]
      · have ha52 : (a.1 52).toNat = y' := by rw [hfr.1 _ (by decide)]; exact hy₃
        simp only [hat, ← h70, ← h71, ha51, ha52, ha3, hCa.hByte1, hCa.hK, toBytes_bytes,
          toNat_num, decH, decodeH_toList]
        funext i
        simp only [Function.update_apply]
        by_cases h0 : i = 0
        · subst h0
          simp [hG.tab0, mgfEntries_enc, enc, bytesOf]
        · by_cases h1 : i = 1
          · subst h1
            simp [hG.tab1, mgfEntries_idx, idx, bytesOf]
          · simp [h0, h1]
      all_goals first | simpa [constRegs] using hCa | simp [← h70, ← h71]
  · refine evalDistEq_of_eq ?_
    simp only [Reduction.program, sampleList, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, decH, toBytes_bytes, decodeH_toList]
    refine bind_congr fun u => ?_
    simp only [ofFn_getD_toList, programWith_eq]
    rfl

theorem mprime_flag (X : List UInt8) :
    Val.num ((if Val.num X.length = Val.num (2 * L + 8) then 1 else 0) *
      if Val.bytes (List.take 8 X) = Val.bytes (List.replicate 8 0) then 1 else 0) =
      Val.num (if isMPrime L X then 1 else 0) := by
  by_cases h1 : X.length = 2 * L + 8 <;> by_cases h2 : List.take 8 X = List.replicate 8 0 <;>
    simp [isMPrime, h1, h2]

theorem hashMiss_spec (hn : 0 < n) {v w : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {X : List UInt8} (hX : v.1 rIn = .bytes X) (hw : Agree v w) (ht : w.1 rTries = .num t) :
    erase scratchH <$> execR hashMiss w =ᵈ hashPost n v <$>
      ((if isMPrime L X then Reduction.sampleRep n e y t else pure (none, t)) >>=
        fun p => match p.1 with
          | some (x, y') => (fun hb => (hb.1, T ++ [(X, hb.1, some (x, y'))] ++ mgfEntries hb.2,
              p.2)) <$> Reduction.program L n y' (X.drop (L + 8))
          | none => (fun h => (h, T ++ [(X, h, none)], p.2)) <$> ($ᵗ Vector UInt8 L : ProbComp _)) := by
  have hC := hw.consts hG.consts
  have hXw : w.1 rIn = .bytes X := (hw.regs rIn rfl (by decide)).trans hX
  simp only [Inverter.hashMiss]
  mach_simp
  simp only [hXw, hC.h2L8, hC.h8, hC.hZeros8, hC.h0, toNat_num, toBytes_bytes, mprime_flag,
    Nat.add_zero]
  generalize hW₂ : ((Function.update (Function.update (_ : Nat → Val) 47 (_ : Val)) 50
    (Val.num 0) : Nat → Val), w.2) = W₂
  have hA₂ : Agree v W₂ := by
    rw [← hW₂]
    exact ((((((hw.update rfl _).update rfl _).update rfl _).update rfl _).update rfl _).update
      rfl _)
  have hC₂ := hA₂.consts hG.consts
  have ht₂ : W₂.1 rTries = .num t := by rw [← hW₂]; simpa using ht
  have h50 : W₂.1 50 = .num 0 := by rw [← hW₂]; simp
  by_cases hM : isMPrime L X
  · simp only [hM, if_true, ne_eq, Val.num.injEq, one_ne_zero, not_false_eq_true]
    rw [map_bind, map_bind]
    refine (bind_proj (fun a : View => (candOf 50 a.1, a.1 rTries))
      (evalDistEq_of_eq (sampleRep_spec hn (Or.inl ⟨rfl, rfl⟩) hC₂ hC₂.hy ht₂))
      (G := fun q => hashPost n v <$> match q.1 with
        | some (x, y') => (fun hb => (hb.1, T ++ [(X, hb.1, some (x, y'))] ++ mgfEntries hb.2,
            q.2.toNat)) <$> Reduction.program L n y' (X.drop (L + 8))
        | none => (fun h => (h, T ++ [(X, h, none)], q.2.toNat)) <$>
            ($ᵗ Vector UInt8 L : ProbComp _)) ?_).trans ?_
    · intro a ha hpa
      simp only [support_map, Set.mem_image] at hpa
      obtain ⟨p, hp, hpa⟩ := hpa
      simp only [Prod.mk.injEq] at hpa
      obtain ⟨hc, h7⟩ := hpa
      have hfr := execR_frame _ _ _ ha
      have hAa : Agree v a := ⟨fun r hr ht' => by
          rw [hfr.1 r (fun hm => by
            have := scratchH_false hr
            simp only [rTries] at ht'
            simp [writes, Inverter.sampleRep, block, lit, rTries] at hm; omega)]
          exact hA₂.regs r hr ht',
        by funext i; rw [hfr.2 i (by simp [inserts, Inverter.sampleRep, block, lit]), hA₂.tabs]⟩
      simp only []
      rw [← hc]
      rcases hp1 : p.1 with _ | ⟨x, y'⟩
      · have ha50 : a.1 50 = .num 0 := by
          rw [hp1] at hc; simp only [candOf] at hc; split at hc
          · simp at hc
          · exact not_not.1 ‹_›
        simp only [ha50, ne_eq, not_true_eq_false, if_false, ← h7, toNat_num, Functor.map_map]
        exact evalDistEq_of_eq (hashFresh_spec hG hX hAa h7.symm)
      · have ha50 : a.1 50 ≠ .num 0 := by
          rw [hp1] at hc; simp only [candOf] at hc; split at hc
          · assumption
          · simp at hc
        have hxy : (a.1 51).toNat = x ∧ (a.1 52).toNat = y' := by
          rw [hp1] at hc; simp only [candOf, ha50, ne_eq, not_false_eq_true, if_true,
            Option.some.injEq, Prod.mk.injEq] at hc
          exact ⟨hc.1.symm, hc.2.symm⟩
        have hlt := sampleRep_support_lt (e := e) (c := y) hn t (x := x) (y' := y') (t' := p.2)
          (by rw [← hp1]; exact hp)
        simp only [ha50, ne_eq, not_false_eq_true, if_true, ← h7, toNat_num, Functor.map_map]
        exact hashEmbed_spec hG hX hAa h7.symm hxy.1 hxy.2 hlt.1 hlt.2
    · simp only [map_bind, bind_map_left, toNat_num]
      exact .rfl
  · simp only [hM, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, pure_bind, h50,
      map_bind, Functor.map_map]
    exact evalDistEq_of_eq (hashFresh_spec hG hX hA₂ ht₂)

theorem hash_spec (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {X : List UInt8} (hX : v.1 rIn = .bytes X) :
    erase scratchH <$> execR hash v =ᵈ hashPost n v <$> (hashImpl L n e y X).run (T, t) := by
  rw [hashImpl_run]
  simp only [Inverter.hash]
  mach_simp
  simp only [hX, toBytes_bytes, hG.tab0, hG.consts.h0]
  rcases hl : lookup T X with _ | d
  · rw [findVal_enc_none hl]
    simp only [if_true, ne_eq, Val.num.injEq, one_ne_zero, not_false_eq_true]
    exact hashMiss_spec hn hG hX (((Agree.refl v).update rfl _).update rfl _)
      (by simpa using hG.tries)
  · obtain ⟨rest, hf⟩ := findVal_enc_some (n := n) hl
    simp only [hf, reduceCtorEq, if_false, ne_eq, not_true_eq_false, map_pure, toBytes_bytes,
      hG.consts.hL, hG.consts.hPadL, toNat_num]
    refine evalDistEq_of_eq (congrArg pure (erase_eq_of (fun r hr => ?_) ?_))
    · have h4 : List.take L (d.toList ++ rest ++ List.replicate L 0) = d.toList := by
        rw [List.append_assoc]; exact List.take_left' (by simp)
      simp only [Function.update_apply, h4]
      split_ifs <;> subst_vars <;> simp_all [scratchH, hG.tries]
    · simp [← hG.tab0, ← hG.tab1]

def Small (n : Nat) (T : Table L) : Prop := ∀ X h x y', (X, h, some (x, y')) ∈ T → x < n ∧ y' < n

theorem small_mgfEntries {T : Table L} (hT : Small n T) (bs : List (List UInt8 × Vector UInt8 L)) :
    Small n (T ++ mgfEntries bs) := by
  intro X h x y' hm
  simp only [List.mem_append] at hm
  rcases hm with hm | hm
  · exact hT X h x y' hm
  · simp [mgfEntries] at hm

theorem hashImpl_small (hn : 0 < n) {T : Table L} (hT : Small n T) {X : List UInt8} {t : Nat}
    {p : Vector UInt8 L × Table L × Nat} (hp : p ∈ support ((hashImpl L n e y X).run (T, t))) :
    Small n p.2.1 := by
  rw [hashImpl_run] at hp
  rcases hl : lookup T X with _ | d
  · simp only [hl, support_bind, Set.mem_iUnion, exists_prop] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases hq1 : q.1 with _ | ⟨x, y'⟩
    · simp only [hq1, support_map, Set.mem_image] at hp
      obtain ⟨h, -, rfl⟩ := hp
      intro X' h' x y' hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hT X' h' x y' hm
      · simp at hm
    · simp only [hq1, support_map, Set.mem_image] at hp
      obtain ⟨hb, -, rfl⟩ := hp
      have hxy : x < n ∧ y' < n := by
        split at hq
        · exact sampleRep_support_lt hn t (t' := q.2) (by rw [← hq1]; exact hq)
        · simp at hq; rw [hq] at hq1; simp at hq1
      refine small_mgfEntries (fun X' h' x₁ y₁ hm => ?_) hb.2
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hT X' h' x₁ y₁ hm
      · simp only [Prod.mk.injEq, Option.some.injEq] at hm
        obtain ⟨-, -, rfl, rfl⟩ := hm
        exact hxy
  · simp only [hl, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact hT

theorem hash_good (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {X : List UInt8} {p : Vector UInt8 L × Table L × Nat}
    (hp : p ∈ support ((hashImpl L n e y X).run (T, t))) :
    Good L n e y (hashPost n v p) p.2.1 p.2.2 where
  consts := hG.consts.of_eq fun r hr => by
    have h1 : scratchH r = false := by revert r hr; decide
    have h2 : r ≠ rTries := by revert r hr; decide
    have h3 : r ≠ rOut := by revert r hr; decide
    simp [hashPost, erase, h1, Function.update_of_ne h2, Function.update_of_ne h3]
  tries := by simp [hashPost, erase, scratchH]
  tab0 := by simp [hashPost, erase]
  tab1 := by simp [hashPost, erase]
  small := hashImpl_small hn hG.small hp

end RsaPss.Proofs.Mach
