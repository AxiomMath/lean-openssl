module

import RsaPss.Proofs.Euf.FlagBound
import all RsaPss.Proofs.Euf.Bridge
import all RsaPss.Proofs.Reduction
import RsaPss.Signer
import IntegerEncodingTheorems

open OracleSpec OracleComp
open Spec.Modarith Spec.Notation

namespace RsaPss.Proofs.Euf

open Reduction

section General

variable {ι : Type} {spec : OracleSpec ι} (w g : ι → ℕ)

theorem WBound.pure {α : Type} (a : α) (M G : ℕ) :
    WBound w g (pure a : OracleComp spec α) M G := trivial

theorem WBound.mono {α : Type} (oa : OracleComp spec α) :
    ∀ {M G M' G' : ℕ}, M ≤ M' → G ≤ G' → WBound w g oa M G → WBound w g oa M' G' := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind t k ih =>
    intro M G M' G' hM hG hb
    rw [WBound, isQueryBound_query_bind_iff] at hb ⊢
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    exact ⟨⟨by omega, by omega⟩, fun u => ih u (by omega) (by omega) (hk u)⟩

theorem WBound.bind {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {M₁ G₁ M₂ G₂ : ℕ} (h₁ : WBound w g oa M₁ G₁) (h₂ : ∀ a, WBound w g (ob a) M₂ G₂) :
    WBound w g (oa >>= ob) (M₁ + M₂) (G₁ + G₂) := by
  induction oa using OracleComp.inductionOn generalizing M₁ G₁ with
  | pure a =>
    rw [pure_bind]
    exact WBound.mono w g _ (by omega) (by omega) (h₂ a)
  | query_bind t k ih =>
    rw [WBound, isQueryBound_query_bind_iff] at h₁
    obtain ⟨⟨hw, hg⟩, hk⟩ := h₁
    rw [bind_assoc, WBound, isQueryBound_query_bind_iff]
    refine ⟨⟨by omega, by omega⟩, fun u => ?_⟩
    have := ih u (hk u)
    rw [show M₁ - w t + M₂ = M₁ + M₂ - w t by omega,
      show G₁ - g t + G₂ = G₁ + G₂ - g t by omega] at this
    exact this

theorem WBound.query (t : ι) {M G : ℕ} (hw : w t ≤ M) (hg : g t ≤ G) :
    WBound w g (liftM (spec.query t) : OracleComp spec _) M G := by
  rw [WBound, isQueryBound_query_iff]; exact ⟨hw, hg⟩

theorem WBound.map {α β : Type} {oa : OracleComp spec α} (f : α → β) {M G : ℕ}
    (h : WBound w g oa M G) : WBound w g (f <$> oa) M G := by
  rw [WBound, isQueryBound_map_iff]; exact h

theorem WBound.mapM {α β : Type} (f : α → OracleComp spec β) {a b : ℕ} :
    ∀ xs : List α, (∀ x ∈ xs, WBound w g (f x) a b) →
      WBound w g (xs.mapM f) (xs.length * a) (xs.length * b)
  | [], _ => by simp only [List.mapM_nil]; trivial
  | x :: xs, h => by
    rw [List.mapM_cons]
    have := WBound.bind w g (h x List.mem_cons_self) fun y =>
      WBound.bind w g (WBound.mapM f xs fun x hx => h x (List.mem_cons_of_mem _ hx))
        fun ys => WBound.pure w g (y :: ys) 0 0
    simp only [Nat.add_zero] at this
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul]
    exact WBound.mono w g _ (by omega) (by omega) this

theorem WBound.simulateQ {ι' : Type} {spec' : OracleSpec ι'} (w' g' : ι' → ℕ)
    (impl : QueryImpl spec (OracleComp spec')) (himpl : ∀ t, WBound w' g' (impl t) (w t) (g t))
    {α : Type} (oa : OracleComp spec α) :
    ∀ {M G : ℕ}, WBound w g oa M G → WBound w' g' (simulateQ impl oa) M G := by
  induction oa using OracleComp.inductionOn with
  | pure a => intros; simp only [simulateQ_pure]; trivial
  | query_bind t k ih =>
    intro M G hb
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    have := WBound.bind w' g' (himpl t) fun u => ih u (hk u)
    rw [show w t + (M - w t) = M by omega, show g t + (G - g t) = G by omega] at this
    exact this

theorem size_le_of_wbound {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp)) (size : σ → ℕ)
    (hsize : ∀ t s, ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + g t)
    {α : Type} (oa : OracleComp spec α) :
    ∀ {M G : ℕ}, WBound w g oa M G → ∀ s, ∀ z ∈ support ((simulateQ impl oa).run s),
      size z.2 ≤ size s + G := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro M G _ s z hz; simp at hz; subst hz; dsimp only; omega
  | query_bind t k ih =>
    intro M G hb s z hz
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := hsize t s y hy
    have h2 := ih y.1 (hk y.1) y.2 z hz
    omega

theorem size_le_of_wbound_inv {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (size : σ → ℕ) (P : σ → Prop)
    (hP : ∀ t s, P s → ∀ z ∈ support ((impl t).run s), P z.2)
    (hsize : ∀ t s, P s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + g t)
    {α : Type} (oa : OracleComp spec α) :
    ∀ {M G : ℕ}, WBound w g oa M G → ∀ s, P s → ∀ z ∈ support ((simulateQ impl oa).run s),
      size z.2 ≤ size s + G ∧ P z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro M G _ s hs z hz; simp at hz; subst hz; exact ⟨by dsimp only; omega, hs⟩
  | query_bind t k ih =>
    intro M G hb s hs z hz
    rw [WBound, isQueryBound_query_bind_iff] at hb
    obtain ⟨⟨hw, hg⟩, hk⟩ := hb
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := hsize t s hs y hy
    have h2 := ih y.1 (hk y.1) y.2 (hP t s hs y hy) z hz
    exact ⟨by omega, h2.2⟩

end General

variable {L : ℕ} (w g : List UInt8 → ℕ)

theorem mapM_mgf_run (seed : List UInt8) : ∀ l : List ℕ, (∀ c ∈ l, c < 256 ^ 4) →
    (List.mapM (fun counter => do
        let C ← OptionT.mk (pure (i2osp counter 4))
        let H ← (OptionT.lift (hq (L := L) (seed ++ C)) : OptionT (OracleComp (hashSpec L)) _)
        pure H.toList) l).run =
      some <$> l.mapM (fun c => (fun H : Vector UInt8 L => H.toList) <$>
        hq (seed ++ (i2osp c 4).getD []))
  | [], _ => by simp
  | c :: l, hl => by
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (i2osp_isSome_of_lt (hl c List.mem_cons_self))
    have ih := mapM_mgf_run seed l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.mapM_cons, OptionT.run_bind, OptionT.run_mk, OptionT.run_lift,
      OptionT.run_pure, pure_bind, bind_assoc, Option.elimM, hC, Option.elim, Option.getD_some]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] at ih ⊢
    congr 1; funext H
    rw [ih]
    simp

theorem wbound_mgf1 (hL : 0 < L) (seed : List UInt8) (len : ℕ) {a b : ℕ}
    (h : ∀ c < ⌈len / L⌉, w (seed ++ (i2osp c 4).getD []) ≤ a ∧
      g (seed ++ (i2osp c 4).getD []) ≤ b) :
    WBound w g (mgf1With (hq (L := L)) seed len).run (⌈len / L⌉ * a) (⌈len / L⌉ * b) := by
  unfold mgf1With
  split
  · exact WBound.pure w g _ _ _
  · rename_i hlen
    have hd : ⌈len / L⌉ ≤ 2 ^ 32 := (Spec.ceilDiv_le_iff hL).2 (by
      rw [Nat.mul_comm]; omega)
    simp only [OptionT.run_bind]
    rw [mapM_mgf_run seed _ fun c hc => by rw [List.mem_range] at hc; omega]
    have hm := WBound.mapM w g (fun c => (fun H : Vector UInt8 L => H.toList) <$>
      hq (L := L) (seed ++ (i2osp c 4).getD [])) (List.range ⌈len / L⌉) fun c hc => by
        rw [List.mem_range] at hc
        exact WBound.map w g _ (WBound.query (spec := hashSpec L) w g _ (h c hc).1 (h c hc).2)
    rw [List.length_range] at hm
    rw [show Spec.ceilDiv len L * a = Spec.ceilDiv len L * a + 0 by rfl,
      show Spec.ceilDiv len L * b = Spec.ceilDiv len L * b + 0 by rfl]
    refine WBound.bind w g (WBound.map w g some hm) fun o => ?_
    cases o <;> simp <;> trivial

theorem length_i2osp_getD_le (c : ℕ) : ((i2osp c 4).getD []).length ≤ 4 := by
  cases h : i2osp c 4 with
  | none => simp
  | some C => simp [length_i2osp h]

theorem sign_split (n d : ℕ) (salt : Vector UInt8 L) (M : List UInt8) (hL : 0 < L)
    (hn : ¬ Spec.ceilDiv (bits n - 1) 8 < L + L + 2) :
    ∃ K : Vector UInt8 L → Vector UInt8 L → OracleComp (hashSpec L) (List UInt8),
      pssSignWith hq ⟨n, d⟩ salt.toList M = (hq M >>= fun v => hq (mPrime v salt) >>= K v) ∧
      ∀ (w g : List UInt8 → ℕ) (a b : ℕ) (v h : Vector UInt8 L),
        (∀ c < mgfBlocks L n, w (blockPt h c) ≤ a ∧ g (blockPt h c) ≤ b) →
        WBound w g (K v h) (mgfBlocks L n * a) (mgfBlocks L n * b) := by
  have hn' : ¬ Spec.ceilDiv (bits n - 1) 8 < L + salt.toList.length + 2 := by simpa using hn
  refine ⟨?K, ?eq, ?bd⟩
  case eq =>
    unfold pssSignWith emsaPssEncodeWith
    simp only [bind_assoc, hn', if_false]
    rfl
  case bd =>
    intro w g a b v h hb
    have hm := wbound_mgf1 w g hL h.toList (Spec.ceilDiv (bits n - 1) 8 - L - 1) (a := a) (b := b)
      fun c hc => hb c hc
    rw [show mgfBlocks L n * a = mgfBlocks L n * a + 0 by rfl,
      show mgfBlocks L n * b = mgfBlocks L n * b + 0 by rfl]
    refine WBound.bind w g hm fun o => ?_
    cases o <;> simp <;> trivial

theorem verify_split (n e : ℕ) (M S : List UInt8) (hL : 0 < L) :
    ∃ (E : Bool) (R : Vector UInt8 L → OracleComp (hashSpec L) Bool),
      pssVerifyWith hq n e M S L = (if E then pure false else hq M >>= R) ∧
      ∀ (w g : List UInt8 → ℕ) (a b a₁ b₁ : ℕ),
        (∀ X : List UInt8, X.length ≤ L + 4 → w X ≤ a ∧ g X ≤ b) →
        (∀ X, w X ≤ a₁ ∧ g X ≤ b₁) →
        ∀ v, WBound w g (R v) (mgfBlocks L n * a + a₁) (mgfBlocks L n * b + b₁) := by
  have hfalse : ∀ (w g : List UInt8 → ℕ) (a b a₁ b₁ : ℕ),
      (∀ X : List UInt8, X.length ≤ L + 4 → w X ≤ a ∧ g X ≤ b) →
      (∀ X, w X ≤ a₁ ∧ g X ≤ b₁) → ∀ v : Vector UInt8 L,
      WBound w g ((fun _ => pure false) v : OracleComp (hashSpec L) Bool)
        (mgfBlocks L n * a + a₁) (mgfBlocks L n * b + b₁) := fun _ _ _ _ _ _ _ _ _ => trivial
  unfold pssVerifyWith
  dsimp only
  split
  · exact ⟨true, _, by simp, hfalse⟩
  split
  · exact ⟨true, _, by simp, hfalse⟩
  split
  · exact ⟨true, _, by simp, hfalse⟩
  rename_i EM _
  unfold emsaPssVerifyWith
  dsimp only
  split
  · exact ⟨true, _, by simp, hfalse⟩
  refine ⟨false, ?R, ?eq, ?bd⟩
  case eq => rfl
  case bd =>
    intro w g a b a₁ b₁ hs ha v
    split
    · trivial
    split
    · trivial
    split
    · trivial
    refine WBound.bind w g (wbound_mgf1 w g hL _ _ (a := a) (b := b) fun c _ => hs _ ?_)
      fun o => ?_
    · have h1 := List.length_take_le L (List.drop (Spec.ceilDiv (bits n - 1) 8 - L - 1) EM)
      have h2 := length_i2osp_getD_le c
      simp only [List.length_append]
      omega
    rcases o with _ | dbMask
    · trivial
    · dsimp only
      split
      · trivial
      rw [show a₁ = a₁ + 0 from rfl, show b₁ = b₁ + 0 from rfl]
      exact WBound.bind w g (WBound.query (spec := hashSpec L) w g _ (ha _).1 (ha _).2)
        fun _ => WBound.pure w g _ 0 0

end RsaPss.Proofs.Euf
