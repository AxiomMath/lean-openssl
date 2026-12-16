module

import RsaPss.Proofs.Machine.Basic
import RsaPss.Proofs.Machine.Tactic
import RsaPss.Proofs.Machine.Sim
import all RsaPss.Proofs.Machine.Inv
import all RsaPss.Proofs.Machine.Prog
import all RsaPss.Proofs.Machine.Hash
import RsaPss.Proofs.Inverter
import all RsaPss.Proofs.Reduction
import IntegerEncodingTheorems
import all RsaVerify
import all CeilDiv
import all RsaPss.Proofs.Natural

open OracleSpec OracleComp Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Mach

open PM Inverter Reduction

variable {L n e y : Nat}

theorem erase_upd_comm {S : Nat → Bool} {d : Nat} (hd : S d = false) (w : View) (x : Val) :
    erase S (upd w d x) = upd (erase S w) d x := by
  refine Prod.ext (funext fun r => ?_) rfl
  by_cases h : r = d
  · subst h; simp [erase, upd, hd]
  · simp [erase, upd, Function.update_of_ne h]

theorem hashCall_spec (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {dst arg : Nat} {X : List UInt8} (hX : v.1 arg = .bytes X) (hd : scratchH dst = false) :
    erase scratchH <$> execR (hashCall dst arg) v =ᵈ
      (fun p => upd (hashPost n (upd v rIn (.bytes X)) p) dst (.bytes p.1.toList)) <$>
        (hashImpl L n e y X).run (T, t) := by
  have hG₁ : Good L n e y (upd v rIn (.bytes X)) T t := hG.update_reg (d := rIn) (by decide) (by decide) _
  let g : View → View := fun w => upd w dst (Op.eval .append [w.1 rOut, w.1 cEmpty])
  have hg : ∀ w, erase scratchH (g w) = g (erase scratchH w) := fun w => by
    simp only [g, erase_upd_comm hd]
    simp [erase, scratchH]
  have hrun : execR (hashCall dst arg) v = g <$> execR Inverter.hash (upd v rIn (.bytes X)) := by
    simp [hashCall, block, execR, copy, hX, hG.consts.hEmpty, g, upd, map_eq_bind_pure_comp,
      Op.eval]
  rw [hrun]
  have hs := hash_spec hn hG₁ (X := X) (by simp [upd])
  have hs2 : g <$> (erase scratchH <$> execR Inverter.hash (upd v rIn (.bytes X))) =ᵈ
      g <$> (hashPost n (upd v rIn (.bytes X)) <$> (hashImpl L n e y X).run (T, t)) :=
    EvalDistEq.map hs g
  refine (evalDistEq_of_eq ?_).trans (hs2.trans ?_)
  · simp only [Functor.map_map, Function.comp_def, hg]
  rw [Functor.map_map]
  refine map_of_support fun p hp => ?_
  have hGp := hash_good hn hG₁ hp
  have h4 : (hashPost n (upd v rIn (.bytes X)) p).1 rOut = .bytes p.1.toList := by
    simp [hashPost, erase, scratchH]
  simp only [Function.comp, g, h4, hGp.consts.hEmpty]
  simp [Op.eval]

def scratchV (r : Nat) : Bool := scratchH r || r == rIn || r == rOut || decide (202 ≤ r ∧ r < 260)

def statePost (n : Nat) (v : View) (p : Table L × Nat) : View :=
  (Function.update v.1 rTries (.num p.2),
    Function.update (Function.update v.2 0 (p.1.map (enc L n))) 1 (p.1.filterMap (idx L n)))

section
variable (L n e y)
def dec (p : List UInt8 × List UInt8) : List UInt8 × Vector UInt8 L × Option (Nat × Nat) :=
  let b := p.2
  (p.1, Vector.ofFn fun i => b.getD i 0,
    if (b.drop L).take 1 = [1] then
      some (os2ip ((b.drop (L + 1)).take (modulusLength n)),
        os2ip (b.drop (L + 1 + modulusLength n)))
    else none)

open Classical in
noncomputable def absL (v : View) : Option (Table L × Nat) :=
  if ∃ T t, Good L n e y v T t then some ((v.2 0).map (dec L n), (v.1 rTries).toNat) else none

end

theorem dec_enc {X : List UInt8} {h : Vector UInt8 L} {o : Option (Nat × Nat)}
    (ho : ∀ x y', o = some (x, y') → x < n ∧ y' < n) :
    dec L n (enc L n (X, h, o)) = (X, h, o) := by
  have hlen : h.toList.length = L := by simp
  have hdig : ∀ rest : List UInt8, (Vector.ofFn fun i : Fin L => (h.toList ++ rest).getD i 0) = h := by
    intro rest
    ext i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hi), hi]
  rcases o with _ | ⟨x, y'⟩
  · have hd : (h.toList ++ [0]).drop L = [0] := List.drop_left' hlen
    simp only [enc, dec, hd, hdig]
    simp
  · obtain ⟨hx, hy⟩ := ho x y' rfl
    obtain ⟨hlx, hox⟩ := bytesOf_spec n hx
    obtain ⟨hly, hoy⟩ := bytesOf_spec n hy
    have hB : h.toList ++ [1] ++ bytesOf n x ++ bytesOf n y' =
        h.toList ++ ([1] ++ (bytesOf n x ++ bytesOf n y')) := by simp
    have hd : (h.toList ++ [1] ++ bytesOf n x ++ bytesOf n y').drop L =
        [1] ++ (bytesOf n x ++ bytesOf n y') := by rw [hB]; exact List.drop_left' hlen
    have hd1 : (h.toList ++ [1] ++ bytesOf n x ++ bytesOf n y').drop (L + 1) =
        bytesOf n x ++ bytesOf n y' := by rw [← List.drop_drop, hd]; rfl
    have hd2 : (h.toList ++ [1] ++ bytesOf n x ++ bytesOf n y').drop
        (L + 1 + modulusLength n) = bytesOf n y' := by
      rw [← List.drop_drop, hd1]; exact List.drop_left' hlx
    have ht : (bytesOf n x ++ bytesOf n y').take (modulusLength n) = bytesOf n x :=
      List.take_left' hlx
    have hdig' := hdig ([1] ++ bytesOf n x ++ bytesOf n y')
    simp only [← List.append_assoc] at hdig'
    simp only [enc, dec, hd, hd1, hd2, ht, hdig']
    simp [hox, hoy]

theorem absL_of_good {v : View} {T : Table L} {t : Nat} (h : Good L n e y v T t) :
    absL L n e y v = some (T, t) := by
  rw [absL, if_pos ⟨T, t, h⟩, h.tab0, h.tries]
  simp only [List.map_map, Val.toNat, Option.some.injEq, Prod.mk.injEq, and_true]
  conv_rhs => rw [← List.map_id T]
  refine List.map_congr_left fun ⟨X, hh, o⟩ hm => ?_
  exact dec_enc (L := L) (n := n) fun x y' ho => h.small X hh x y' (ho ▸ hm)

theorem good_of_absL {v : View} {T : Table L} {t : Nat} (h : absL L n e y v = some (T, t)) :
    Good L n e y v T t := by
  unfold absL at h
  split at h
  · rename_i hex
    obtain ⟨T', t', hg⟩ := hex
    have := absL_of_good hg
    rw [absL, if_pos ⟨T', t', hg⟩, h] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hg
  · cases h


theorem absL_erase {S : Nat → Bool} (hC : ∀ r ∈ constRegs, S r = false) (hT : S rTries = false)
    (v : View) : absL L n e y (erase S v) = absL L n e y v := by
  have key : ∀ T t, Good L n e y (erase S v) T t ↔ Good L n e y v T t := fun T t => by
    constructor <;> intro h
    · exact ⟨h.consts.of_eq fun r hr => by simp [erase, hC r hr], by simpa [erase, hT] using h.tries,
        h.tab0, h.tab1, h.small⟩
    · exact ⟨h.consts.of_eq fun r hr => by simp [erase, hC r hr], by simpa [erase, hT] using h.tries,
        h.tab0, h.tab1, h.small⟩
  by_cases hex : ∃ T t, Good L n e y v T t
  · obtain ⟨T, t, hg⟩ := hex
    rw [absL, absL, if_pos ⟨T, t, (key T t).2 hg⟩, if_pos ⟨T, t, hg⟩]
    simp [erase, hT]
  · rw [absL, absL, if_neg (fun ⟨T, t, hg⟩ => hex ⟨T, t, (key T t).1 hg⟩), if_neg hex]

theorem not_const_of {d : Nat} (hd : 202 ≤ d ∧ d < 260) : d ∉ constRegs := by
  intro hm; simp [constRegs] at hm; omega

def VPost {β : Type} (n : Nat) (v : View) (c : StateT (Table L × Nat) ProbComp β)
    (s : Table L × Nat) : ProbComp View :=
  (fun p => erase scratchV (statePost n v p.2)) <$> c.run s

structure InvV (v w : View) (T : Table L) (t : Nat) : Prop where
  good : Good L n e y w T t
  regs : ∀ r, scratchV r = false → r ≠ rTries → w.1 r = v.1 r
  tabs : ∀ i, i ≠ 0 → i ≠ 1 → w.2 i = v.2 i

theorem InvV.post {v w : View} {T : Table L} {t : Nat} (hI : InvV (n := n) (e := e) (y := y) v w T t) :
    erase scratchV w = erase scratchV (statePost n v (T, t)) := by
  refine erase_eq_of (fun r hr => ?_) ?_
  · by_cases h7 : r = rTries
    · subst h7; simp [statePost, hI.good.tries]
    · simp only [statePost, Function.update_of_ne h7]; exact hI.regs r hr h7
  · funext i
    simp only [statePost, Function.update_apply]
    split_ifs with h1 h0
    · subst h1; exact hI.good.tab1
    · subst h0; exact hI.good.tab0
    · exact hI.tabs i h0 h1

theorem InvV.pure {v w : View} {T : Table L} {t : Nat} (hI : InvV (n := n) (e := e) (y := y) v w T t)
    {β : Type} (b : β) :
    erase scratchV <$> (Pure.pure w : ProbComp View) =ᵈ VPost n v (Pure.pure b) (T, t) := by
  refine evalDistEq_of_eq ?_
  simp [VPost, hI.post]

theorem InvV.upd {v w : View} {T : Table L} {t : Nat} (hI : InvV (n := n) (e := e) (y := y) v w T t)
    {d : Nat} (hd : 202 ≤ d ∧ d < 260) (x : Val) : InvV (n := n) (e := e) (y := y) v (upd w d x) T t where
  good := hI.good.update_reg (not_const_of hd) (by simp only [rTries]; omega) x
  regs := fun r hr h7 => by
    have : r ≠ d := fun h => by subst h; simp [scratchV, hd] at hr
    simp only [Mach.upd, Function.update_of_ne this]
    exact hI.regs r hr h7
  tabs := hI.tabs

theorem Good.of_erase {S : Nat → Bool} (hC : ∀ r ∈ constRegs, S r = false) (hT : S rTries = false)
    {a : View} {T : Table L} {t : Nat} (h : Good L n e y (erase S a) T t) : Good L n e y a T t :=
  ⟨h.consts.of_eq fun r hr => by simp [erase, hC r hr], by simpa [erase, hT] using h.tries,
    h.tab0, h.tab1, h.small⟩

theorem hashCall_bind (hn : 0 < n) {v w : View} {T : Table L} {t : Nat}
    (hI : InvV (n := n) (e := e) (y := y) v w T t)
    {dst arg : Nat} {X : List UInt8} (hX : w.1 arg = .bytes X) (hd : 202 ≤ dst ∧ dst < 260)
    {β : Type} (K : View → ProbComp View) (c : Vector UInt8 L → StateT (Table L × Nat) ProbComp β)
    (hK : ∀ a h T' t', InvV (n := n) (e := e) (y := y) v a T' t' → a.1 dst = .bytes h.toList →
      (∀ r, scratchH r = false → r ≠ rIn → r ≠ rOut → r ≠ rTries → r ≠ dst → a.1 r = w.1 r) →
      erase scratchV <$> K a =ᵈ VPost n v (c h) (T', t')) :
    erase scratchV <$> (execR (hashCall dst arg) w >>= K) =ᵈ
      VPost n v (hashImpl L n e y X >>= c) (T, t) := by
  have hdS : scratchH dst = false := by simp [scratchH]; omega
  have hspec := hashCall_spec hn hI.good hX hdS
  have hG₁ : Good L n e y (upd w rIn (.bytes X)) T t :=
    hI.good.update_reg (d := rIn) (by decide) (by decide) _
  let W : Vector UInt8 L × Table L × Nat → View := fun p =>
    upd (hashPost n (upd w rIn (.bytes X)) p) dst (.bytes p.1.toList)
  have hW : ∀ p ∈ support ((hashImpl L n e y X).run (T, t)), Good L n e y (W p) p.2.1 p.2.2 :=
    fun p hp => (hash_good hn hG₁ hp).update_reg (d := dst)
      (not_const_of hd)
      (by simp only [rTries]; omega) _
  have hWd : ∀ p, (W p).1 dst = .bytes p.1.toList := fun p => by simp [W, upd]
  have hWr : ∀ p r, scratchH r = false → r ≠ rIn → r ≠ rOut → r ≠ rTries → r ≠ dst →
      (W p).1 r = w.1 r := fun p r hr h3 h4 h7 hd' => by
    simp [W, upd, hashPost, erase, hr, Function.update_of_ne h3, Function.update_of_ne h4,
      Function.update_of_ne h7, Function.update_of_ne hd']
  have hWt : ∀ p i, i ≠ 0 → i ≠ 1 → (W p).2 i = w.2 i := fun p i h0 h1 => by
    simp [W, upd, hashPost, erase, Function.update_of_ne h0, Function.update_of_ne h1]
  let G : View → ProbComp View := fun x => match absL L n e y x with
    | some s => VPost n v (c (decH (x.1 dst))) s
    | none => Pure.pure x
  have hGW : ∀ p ∈ support ((hashImpl L n e y X).run (T, t)), G (W p) = VPost n v (c p.1) p.2 :=
    fun p hp => by
      simp only [G, absL_of_good (hW p hp), hWd, decH, toBytes_bytes, ofFn_getD_toList]
  rw [map_bind]
  refine (bind_proj (erase scratchH) hspec (G := G) ?_).trans ?_
  · intro a _ hpa
    simp only [support_map, Set.mem_image] at hpa
    obtain ⟨p, hp, hpa⟩ := hpa
    change W p = erase scratchH a at hpa
    rw [← hpa, hGW p hp]
    have hGa : Good L n e y a p.2.1 p.2.2 :=
      Good.of_erase (S := scratchH) (by decide) (by decide) (hpa ▸ hW p hp)
    have hra : ∀ r, scratchH r = false → a.1 r = (W p).1 r := fun r hr => by
      rw [hpa]; simp [erase, hr]
    refine hK a p.1 p.2.1 p.2.2 ⟨hGa, fun r hr h7 => ?_, fun i h0 h1 => ?_⟩ ?_ ?_
    · have hrH : scratchH r = false := by simp [scratchV] at hr; simp [hr]
      have h3 : r ≠ rIn := fun h => by subst h; simp [scratchV] at hr
      have h4 : r ≠ rOut := fun h => by subst h; simp [scratchV] at hr
      have hd' : r ≠ dst := fun h => by subst h; simp [scratchV, hd] at hr
      rw [hra r hrH, hWr p r hrH h3 h4 h7 hd']; exact hI.regs r hr h7
    · rw [show a.2 = (W p).2 from by rw [hpa]; rfl, hWt p i h0 h1]; exact hI.tabs i h0 h1
    · rw [hra dst hdS]; exact hWd p
    · intro r hr h3 h4 h7 hd'; rw [hra r hr]; exact hWr p r hr h3 h4 h7 hd'
  · rw [bind_map_left]
    simp only [VPost, StateT.run_bind, map_bind]
    exact evalDistEq_bind_of_support _ fun p hp => evalDistEq_of_eq (hGW p hp)

theorem hashCall_last (hn : 0 < n) {v w : View} {T : Table L} {t : Nat}
    (hI : InvV (n := n) (e := e) (y := y) v w T t)
    {dst arg : Nat} {X : List UInt8} (hX : w.1 arg = .bytes X) (hd : 202 ≤ dst ∧ dst < 260)
    {β : Type} (f : Vector UInt8 L → β) :
    erase scratchV <$> execR (hashCall dst arg) w =ᵈ VPost n v (f <$> hashImpl L n e y X) (T, t) := by
  have := hashCall_bind hn hI hX hd Pure.pure (fun h => Pure.pure (f h))
    (fun a h T' t' hIa _ _ => hIa.pure _)
  simpa only [bind_pure, bind_pure_comp] using this

def mgfBlock (L n e y : Nat) (seed : List UInt8) (c : Nat) :
    StateT (Table L × Nat) ProbComp (List UInt8) :=
  (fun H : Vector UInt8 L => H.toList) <$> hashImpl L n e y (seed ++ (i2osp c 4).getD [])

def mgfBody : Stmt := block [
  .op 235 .i2osp [234, c4], .op 236 .append [228, 235],
  hashCall 237 236,
  .op 233 .append [233, 237],
  .op 234 .add [234, c1]]

theorem mgfLoop_split : mgfLoop = .seq (copy 233 cEmpty) (.seq (.op 234 .add [c0, c0])
    (.loop cB c1 mgfBody)) := rfl

def mgfRegs : List Nat := [rIn, rOut, rTries, 233, 234, 235, 236, 237]

theorem mgfLoop_aux (hn : 0 < n) {v : View} (seed : List UInt8) {β : Type}
    (K : View → ProbComp View) (cc : List (List UInt8) → StateT (Table L × Nat) ProbComp β) :
    ∀ (k : Nat) (w : View) (T : Table L) (t c : Nat) (pre : List (List UInt8)),
      InvV (n := n) (e := e) (y := y) v w T t → w.1 228 = .bytes seed → w.1 234 = .num c →
      w.1 233 = .bytes pre.flatten →
      (∀ a T' t' bs, InvV (n := n) (e := e) (y := y) v a T' t' →
        a.1 233 = .bytes (pre ++ bs).flatten →
        (∀ r, scratchH r = false → r ∉ mgfRegs → a.1 r = w.1 r) →
        erase scratchV <$> K a =ᵈ VPost n v (cc (pre ++ bs)) (T', t')) →
      erase scratchV <$> (loopR c1 (execR mgfBody) k w >>= K) =ᵈ
        VPost n v ((List.range' c k).mapM (mgfBlock L n e y seed) >>= fun bs => cc (pre ++ bs))
          (T, t)
  | 0, w, T, t, c, pre, hI, _, _, _, hK => by
    simp only [loopR_zero, pure_bind, List.range'_zero, List.mapM_nil]
    simpa using hK w T t [] hI (by simpa using ‹w.1 233 = _›) (fun _ _ _ => rfl)
  | k + 1, w, T, t, c, pre, hI, h228, h234, h233, hK => by
    have hC := hI.good.consts
    rw [loopR_succ, if_pos (by rw [hC.h1]; simp), bind_assoc]
    have hr : ((List.range' c (k + 1)).mapM (mgfBlock L n e y seed) >>= fun bs => cc (pre ++ bs)) =
        hashImpl L n e y (seed ++ (i2osp c 4).getD []) >>= fun h =>
          (List.range' (c + 1) k).mapM (mgfBlock L n e y seed) >>= fun bs =>
            cc ((pre ++ [h.toList]) ++ bs) := by
      simp [List.range'_succ, List.mapM_cons, mgfBlock, bind_assoc, map_eq_bind_pure_comp]
    rw [hr]
    simp only [mgfBody, block, execR, pure_bind, bind_assoc]
    simp only [Op.eval, List.map, upd, Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false,
      h234, h228, hC.h4, toNat_num, toBytes_bytes, c4]
    refine hashCall_bind hn ((hI.upd (d := 235) (by omega) _).upd (d := 236) (by omega) _)
      (X := seed ++ (i2osp c 4).getD []) (by simp [Mach.upd]) (by omega) _ _ ?_
    intro a h T' t' hIa ha237 hagree
    have ha233 : a.1 233 = .bytes pre.flatten := by
      rw [hagree 233 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [Mach.upd] using h233
    have ha234 : a.1 234 = .num c := by
      rw [hagree 234 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [Mach.upd] using h234
    have ha228 : a.1 228 = .bytes seed := by
      rw [hagree 228 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [Mach.upd] using h228
    have hCa := hIa.good.consts
    simp only [ha233, ha237, ha234, hCa.h1, toNat_num, toBytes_bytes, c1]
    refine mgfLoop_aux hn seed K cc k _ T' t' (c + 1) (pre ++ [h.toList])
      ((hIa.upd (d := 233) (by omega) _).upd (d := 234) (by omega) _)
      (by simp [Mach.upd, ha228]) (by simp [Mach.upd]) (by simp [Mach.upd]) ?_
    intro a' T'' t'' bs hIa' ha'233 hagree'
    rw [List.append_assoc, List.singleton_append] at ha'233 ⊢
    refine hK a' T'' t'' (h.toList :: bs) hIa' ha'233 fun r hr hm => ?_
    simp only [mgfRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨h3, h4, h7, h233', h234', h235, h236, h237⟩ := hm
    have hm' : r ∉ mgfRegs := by
      simp only [mgfRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h3, h4, h7, h233', h234', h235, h236, h237⟩
    rw [hagree' r hr hm']
    simp only [Function.update_of_ne h234', Function.update_of_ne h233']
    rw [hagree r hr h3 h4 h7 h237]
    simp only [Mach.upd, Function.update_of_ne h236, Function.update_of_ne h235]

theorem mgfLoop_bind (hn : 0 < n) {v w : View} {T : Table L} {t : Nat}
    (hI : InvV (n := n) (e := e) (y := y) v w T t) {seed : List UInt8} (h228 : w.1 228 = .bytes seed)
    {β : Type} (K : View → ProbComp View) (cc : List (List UInt8) → StateT (Table L × Nat) ProbComp β)
    (hK : ∀ a T' t' bs, InvV (n := n) (e := e) (y := y) v a T' t' → a.1 233 = .bytes bs.flatten →
      (∀ r, scratchH r = false → r ∉ mgfRegs → a.1 r = w.1 r) →
      erase scratchV <$> K a =ᵈ VPost n v (cc bs) (T', t')) :
    erase scratchV <$> (execR mgfLoop w >>= K) =ᵈ
      VPost n v ((List.range (mgfBlocks L n)).mapM (mgfBlock L n e y seed) >>= cc) (T, t) := by
  have hC := hI.good.consts
  rw [mgfLoop_split]
  simp only [execR, copy, Op.eval, List.map, pure_bind, bind_assoc, upd, Function.update_apply,
    Nat.reduceEqDiff, ite_true, ite_false, hC.hEmpty, hC.h0, toNat_num, toBytes_bytes, c0, cEmpty, cB,
    hC.hB]
  rw [List.range_eq_range']
  have := mgfLoop_aux (n := n) (e := e) (y := y) hn (v := v) seed K cc (mgfBlocks L n)
    (upd (upd w 233 (.bytes [])) 234 (.num 0)) T t 0 []
    ((hI.upd (d := 233) (by omega) _).upd (d := 234) (by omega) _) (by simp [Mach.upd, h228])
    (by simp [Mach.upd]) (by simp [Mach.upd]) (fun a T' t' bs hIa ha hagree => by
      refine hK a T' t' bs hIa (by simpa using ha) fun r hr hm => ?_
      rw [hagree r hr hm]
      have h233 : r ≠ 233 := fun h => hm (by simp [h, mgfRegs])
      have h234 : r ≠ 234 := fun h => hm (by simp [h, mgfRegs])
      simp [Mach.upd, Function.update_of_ne h233, Function.update_of_ne h234])
  simpa [Mach.upd] using this

theorem mapM_optionT {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : List UInt8 → m (Vector UInt8 L)) (seed : List UInt8) :
    ∀ (l : List Nat), (∀ c ∈ l, c < 2 ^ 32) →
      (List.mapM (fun counter => do
          let C ← OptionT.mk (pure (i2osp counter 4))
          let H ← (OptionT.lift (hash (seed ++ C)) : OptionT m (Vector UInt8 L))
          pure H.toList) l).run =
        some <$> l.mapM (fun c => (fun H : Vector UInt8 L => H.toList) <$>
          hash (seed ++ (i2osp c 4).getD []))
  | [], _ => by simp
  | c :: l, hl => by
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1
      (i2osp_isSome_of_lt (x := c) (k := 4) (by have := hl c (by simp); omega))
    simp only [List.mapM_cons, OptionT.run_bind, OptionT.run_mk, OptionT.run_lift, OptionT.run_pure,
      pure_bind, bind_assoc, Option.elimM, hC, Option.elim, Option.getD_some]
    have ih := mapM_optionT hash seed l fun c' hc' => hl c' (by simp [hc'])
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] at ih ⊢
    refine bind_congr fun H => ?_
    rw [ih]
    simp

theorem mgf1With_run (seed : List UInt8) (len : Nat) (h : ¬ 2 ^ 32 * L < len) :
    (mgf1With (hashImpl L n e y) seed len).run =
      (fun bs => some (bs.flatten.take len)) <$>
        (List.range (Spec.ceilDiv len L)).mapM (mgfBlock L n e y seed) := by
  unfold mgf1With
  rw [if_neg h]
  simp only [OptionT.run_bind, Option.elimM]
  rw [mapM_optionT]
  · simp only [bind_map_left, Option.elim, OptionT.run_pure, map_eq_bind_pure_comp]
    simp only [bind_assoc, Function.comp_apply, pure_bind]
    rfl
  · intro c hc
    rw [List.mem_range] at hc
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp [Spec.ceilDiv] at hc
    · have : Spec.ceilDiv len L ≤ 2 ^ 32 := by
        simp only [Spec.ceilDiv]
        have h' : len ≤ 2 ^ 32 * L := Nat.le_of_not_lt h
        have : (len + L - 1) / L < 2 ^ 32 + 1 :=
          (Nat.div_lt_iff_lt_mul hL).2 (by rw [Nat.add_mul, one_mul]; omega)
        omega
      omega

theorem InvV.upd' {v : View} {r : Nat → Val} {tb : Nat → List (List UInt8 × List UInt8)}
    {T : Table L} {t : Nat} (hI : InvV (n := n) (e := e) (y := y) v (r, tb) T t) {d : Nat}
    (hd : 202 ≤ d ∧ d < 260) (x : Val) :
    InvV (n := n) (e := e) (y := y) v (Function.update r d x, tb) T t :=
  hI.upd hd x

theorem eval_clearTop (k a : Val) :
    Op.eval .clearTop [k, a] = .bytes (clearLeftmostBits k.toNat a.toBytes) := by
  simp only [Op.eval]
  cases a.toBytes <;> rfl

theorem flag_ne (p : Prop) [Decidable p] : (Val.num (if p then 1 else 0) ≠ Val.num 0) ↔ p := by
  by_cases h : p <;> simp [h]

theorem rsavp1_flag (n e s : Nat) :
    (Val.num (((((if Val.num (n % 2) = Val.num 1 then 1 else 0) * if e < n then 1 else 0) *
        if bits n < 16385 then 1 else 0) *
        (if 0 < (if bits n < 3073 then 1 else 0) + (if bits e < 65 then 1 else 0) then 1 else 0)) *
        if s < n then 1 else 0) ≠ Val.num 0) ↔ (publicKeyOk n e && decide (s < n)) = true := by
  simp only [publicKeyOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
  split_ifs <;> simp_all <;> omega

theorem drop_length_sub_one (l : List UInt8) : l.drop (l.length - 1) = l.getLast?.toList := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢; simp [ih]

theorem take_one_drop (l : List UInt8) (p : Nat) (b : UInt8) :
    (l.drop p).take 1 = [b] ↔ l[p]? = some b := by
  rw [← List.head?_drop]
  cases l.drop p <;> simp

theorem emLen_ne_zero_of {n m : Nat} (hm : m < n) (h : i2osp m (emLen n) = none) : emLen n ≠ 0 := by
  intro h0
  rw [i2osp_eq_none_iff, h0] at h
  have h2 : 2 ≤ n := by simp at h; omega
  have : 2 ≤ bits n := by
    by_contra hb
    have := (bits_le_iff n 1).1 (by omega)
    omega
  simp only [emLen, Spec.ceilDiv] at h0
  omega

theorem verify_spec (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {M S : List UInt8} (hM : v.1 200 = .bytes M) (hS : v.1 201 = .bytes S) :
    erase scratchV <$> execR Inverter.verify v =ᵈ
      (fun p => erase scratchV (statePost n v p.2)) <$>
        (pssVerifyWith (hashImpl L n e y) n e M S L).run (T, t) := by
  have hI : InvV (n := n) (e := e) (y := y) v (v.1, v.2) T t :=
    ⟨hG, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hC := hG.consts
  show _ =ᵈ VPost n v (pssVerifyWith (hashImpl L n e y) n e M S L) (T, t)
  simp only [Inverter.verify, block, execR, List.map, eval_clearTop]
  mach_simp
  simp only [hS, hM, hC.hK, hC.hn, hC.he, hC.h0, hC.h1, hC.h2, hC.hBits, hC.h16385, hC.h3073, hC.h65,
    hC.hEm, toNat_num, toBytes_bytes]
  simp only [show n ≠ 0 from hn.ne', if_false, ite_false, ↓reduceIte]
  have hem : Spec.ceilDiv (bits n - 1) 8 = emLen n := rfl
  unfold pssVerifyWith
  simp only [hem]
  by_cases h1 : modulusLength n < S.length
  · simp only [h1, flag_ne, if_true]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hI | refine InvV.upd' ?_ (by omega) _)
  simp only [h1, flag_ne, if_false, rsavp1_flag]
  unfold rsavp1
  by_cases h2 : (publicKeyOk n e && decide (OS2IP(S) < n)) = true
  swap
  · simp only [h2, if_false, Bool.false_eq_true]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hI | refine InvV.upd' ?_ (by omega) _)
  simp only [h2, if_true]
  have hmn : OS2IP(S).powMod e n < n := by
    rw [Nat.powMod_def]; exact Nat.mod_lt _ hn
  rcases hEM : I2OSP(OS2IP(S).powMod e n, emLen n) with _ | EM
  · have := emLen_ne_zero_of hmn hEM
    simp only [Option.getD_none, List.length_nil, Val.num.injEq, flag_ne, Ne.symm this, if_false]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hI | refine InvV.upd' ?_ (by omega) _)
  have hlen : EM.length = emLen n := length_i2osp hEM
  simp only [Option.getD_some, hlen, Val.num.injEq, flag_ne, if_true]
  unfold emsaPssVerifyWith
  simp only [hem, hlen, ne_eq, not_true_eq_false, if_false]
  refine hashCall_bind hn ?_ (X := M) (by simp [hM]) (by omega) _ _ ?_
  · repeat' (first | exact hI | refine InvV.upd' ?_ (by omega) _)
  intro a h T' t' hIa ha221 hagree
  have hCa := hIa.good.consts
  have hIa' : InvV (n := n) (e := e) (y := y) v (a.1, a.2) T' t' := hIa
  have h218 : a.1 218 = .bytes EM := by
    rw [hagree 218 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
  have h219 : a.1 219 = .num (emLen n) := by
    rw [hagree 219 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hlen]
  simp only [h218, h219, hCa.hEm, hCa.h2L2, hCa.h1, hCa.hByteBC, hCa.hUnused, hCa.hMLen, hCa.hMaxMask,
    hCa.h0, hCa.hL, toNat_num, toBytes_bytes]
  have h2L : L + L + 2 = 2 * L + 2 := by omega
  rw [h2L]
  by_cases h3 : emLen n < 2 * L + 2
  · simp only [h3, if_true]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hIa' | refine InvV.upd' ?_ (by omega) _)
  simp only [h3, if_false]
  have hml : emLen n - L - 1 = maskLen L n := rfl
  simp only [hml, hem]
  have hlast : (Val.bytes (List.drop (emLen n - 1) EM) = Val.bytes [188]) ↔
      EM.getLast? = some 188 := by
    rw [← hlen, drop_length_sub_one]
    cases EM.getLast? <;> simp
  by_cases h4 : EM.getLast? = some 188
  swap
  · simp only [hlast, h4, if_false, if_true, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hIa' | refine InvV.upd' ?_ (by omega) _)
  simp only [hlast, h4, if_true, bne_self_eq_false, Bool.false_eq_true, if_false]
  by_cases h5 : clearLeftmostBits (8 * emLen n - (bits n - 1)) (List.take (maskLen L n) EM) =
      List.take (maskLen L n) EM
  swap
  · simp only [h5, if_false, zero_mul, ne_eq, not_true_eq_false, bne_iff_ne, not_false_eq_true,
      if_true, Val.bytes.injEq]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hIa' | refine InvV.upd' ?_ (by omega) _)
  simp only [h5, if_true, bne_self_eq_false, Bool.false_eq_true, if_false, one_mul]
  by_cases h6 : 2 ^ 32 * L < maskLen L n
  · simp only [h6, if_true, Val.num.injEq, one_ne_zero, if_false, ne_eq, not_true_eq_false]
    have : (mgf1With (hashImpl L n e y) (List.take L (List.drop (maskLen L n) EM)) (maskLen L n)).run =
        pure none := by
      unfold mgf1With; rw [if_pos h6]; rfl
    rw [this, pure_bind]
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hIa' | refine InvV.upd' ?_ (by omega) _)
  simp only [h6, if_false, if_true, ne_eq, Val.num.injEq, one_ne_zero, not_false_eq_true]
  rw [mgf1With_run _ _ h6, bind_map_left]
  refine mgfLoop_bind hn ?_ (seed := List.take L (List.drop (maskLen L n) EM)) (by simp) _ _ ?_
  · repeat' (first | exact hIa' | refine InvV.upd' ?_ (by omega) _)
  intro a2 T2 t2 bs hIa2 h233 hagree2
  have hCa2 := hIa2.good.consts
  have hIa2' : InvV (n := n) (e := e) (y := y) v (a2.1, a2.2) T2 t2 := hIa2
  have h226 : a2.1 226 = .bytes (List.take (maskLen L n) EM) := by
    rw [hagree2 226 (by decide) (by decide)]; simp
  have h221 : a2.1 221 = .bytes h.toList := by
    rw [hagree2 221 (by decide) (by decide)]; simp [ha221]
  dsimp only
  simp only [verifyDB, block, execR, List.map, eval_clearTop]
  mach_simp
  simp only [h233, h226, h221, hCa2.hMLen, hCa2.hUnused, hCa2.hPs, hCa2.h0, hCa2.h1, hCa2.hByte1,
    hCa2.hL, hCa2.hZeros8, toNat_num, toBytes_bytes, i2osp_zero]
  have hps : emLen n - L - L - 2 = emLen n - (2 * L + 2) := by omega
  rw [hps]
  set DB := clearLeftmostBits (8 * emLen n - (bits n - 1)) (List.zipWith (fun x1 x2 => x1 ^^^ x2)
    (List.take (maskLen L n) EM) (List.take (maskLen L n) bs.flatten)) with hDB
  simp only [Val.bytes.injEq, take_one_drop]
  by_cases h7 : List.take (emLen n - (2 * L + 2)) DB = List.replicate (emLen n - (2 * L + 2)) 0 ∧
      DB[emLen n - (2 * L + 2)]? = some 1
  swap
  · have h7' : (List.take (emLen n - (2 * L + 2)) DB != List.replicate (emLen n - (2 * L + 2)) 0 ||
        DB[emLen n - (2 * L + 2)]? != some 1) = true := by
      rw [not_and_or] at h7
      rcases h7 with h7 | h7 <;> simp [h7]
    have h7'' : ¬ ((if List.take (emLen n - (2 * L + 2)) DB = List.replicate (emLen n - (2 * L + 2)) 0
        then 1 else 0) * (if DB[emLen n - (2 * L + 2)]? = some 1 then 1 else 0) ≠ 0) := by
      rw [not_and_or] at h7
      rcases h7 with h7 | h7 <;> simp [h7]
    simp only [h7', if_true, ne_eq, Val.num.injEq]
    rw [if_neg h7'']
    refine InvV.pure (e := e) (y := y) ?_ _
    repeat' (first | exact hIa2' | refine InvV.upd' ?_ (by omega) _)
  obtain ⟨h7a, h7b⟩ := h7
  simp only [h7a, h7b, bne_self_eq_false, Bool.false_eq_true, Bool.or_self, if_false, if_true,
    mul_one, ne_eq, Val.num.injEq, one_ne_zero, not_false_eq_true]
  refine hashCall_last hn ?_ (dst := 253) (arg := 252)
    (X := List.replicate 8 0 ++ h.toList ++ DB.drop (DB.length - L)) ?_ (by omega) _
  · repeat' (first | exact hIa2' | refine InvV.upd' ?_ (by omega) _)
  · simp

def hq (x : List UInt8) : OracleComp (List UInt8 →ₒ Vector UInt8 L) (Vector UInt8 L) :=
  liftM ((List UInt8 →ₒ Vector UInt8 L).query x)

theorem pssVerifyWith_sim (M S : List UInt8) :
    pssVerifyWith (hashImpl L n e y) n e M S L =
      simulateQ (hashImpl L n e y) (pssVerifyWith hq n e M S L) := by
  rw [Proofs.pssVerifyWith_natural (fun mx => simulateQ (hashImpl L n e y) mx)
    (fun a => simulateQ_pure _ a) (fun mx my => simulateQ_bind _ mx my)]
  simp [hq]

theorem simulateQ_small (hn : 0 < n) {α : Type} (oa : OracleComp (List UInt8 →ₒ Vector UInt8 L) α) :
    ∀ s : Table L × Nat, Small n s.1 →
      ∀ p ∈ support ((simulateQ (hashImpl L n e y) oa).run s), Small n p.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s hs p hp; simp at hp; subst hp; exact hs
  | query_bind q k ih =>
    intro s hs p hp
    simp only [simulateQ_query_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
      exists_prop, OracleComp.liftM_run_StateT] at hp
    obtain ⟨r, hr, hp⟩ := hp
    obtain ⟨T, t⟩ := s
    exact ih r.1 r.2 (hashImpl_small hn hs (by simpa using hr)) p hp

theorem verify_good (hn : 0 < n) {v : View} {T : Table L} {t : Nat} (hG : Good L n e y v T t)
    {M S : List UInt8} {p : Bool × Table L × Nat}
    (hp : p ∈ support ((pssVerifyWith (hashImpl L n e y) n e M S L).run (T, t))) :
    Good L n e y (statePost n v p.2) p.2.1 p.2.2 where
  consts := hG.consts.of_eq fun r hr => by
    have h7 : r ≠ rTries := by revert r hr; decide
    simp [statePost, Function.update_of_ne h7]
  tries := by simp [statePost]
  tab0 := by simp [statePost]
  tab1 := by simp [statePost]
  small := by
    rw [pssVerifyWith_sim] at hp
    exact simulateQ_small hn _ (T, t) hG.small p hp

end RsaPss.Proofs.Mach
