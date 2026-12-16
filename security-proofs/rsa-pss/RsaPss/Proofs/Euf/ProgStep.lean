module

import RsaPss.Proofs.Euf.Approx
import all RsaPss.Proofs.Euf.Program
import all RsaPss.Proofs.Euf.Arith

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal
open Spec.Modarith

namespace RsaPss.Proofs.Euf

open Reduction

theorem wp_uniform_avg {α : Type} [SampleableType α] [Fintype α] (g : α → ℝ≥0∞) :
    wp ($ᵗ α) g = (∑ a, g a) / Fintype.card α := by
  let : MeasurableSpace α := ⊤
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ]

section Rep

variable (n e c : ℕ)

variable {n e c} in
theorem wp_sampleRep_succ (hn : 0 < n) (hok : RepOk n e c) (G : Option (ℕ × ℕ) × ℕ → ℝ≥0∞)
    (R : ℕ) :
    wp (sampleRep n e c (R + 1)) G =
      2 * (∑ x ∈ validTries n e c, G (some (x.val, repOf n e c x.val), R)) / (n - 1 + 1 : ℕ) +
        failProb n e c * wp (sampleRep n e c R) G := by
  classical
  simp only [sampleRep]
  rw [wp_bind]
  let : MeasurableSpace (Fin (n - 1 + 1)) := ⊤
  rw [wp_eq_lintegral _ _ Measurable.of_discrete, ProbComp.lintegral_evalDist_uniformFin]
  rw [failProb, validTries]
  have hsplit : ∀ x : Fin (n - 1 + 1),
      wp (if validRep n (c * Nat.powMod x.val e n % n) then pure (some (x.val,
          c * Nat.powMod x.val e n % n), R) else if validRep n (n - c * Nat.powMod x.val e n % n)
          then pure (some ((n - x.val) % n, n - c * Nat.powMod x.val e n % n), R)
          else sampleRep n e c R) G =
        (if validRep n (repOf n e c x.val) = true then G (some (x.val, repOf n e c x.val), R)
          else 0) +
        ((if validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = true
          then G (some ((n - x.val) % n, n - repOf n e c x.val), R) else 0) +
        (if validRep n (repOf n e c x.val) = false ∧ validRep n (n - repOf n e c x.val) = false
          then wp (sampleRep n e c R) G else 0)) := by
    intro x
    unfold repOf
    cases validRep n (c * Nat.powMod x.val e n % n) <;>
      cases validRep n (n - c * Nat.powMod x.val e n % n) <;> simp
  simp only [hsplit, Finset.sum_add_distrib, ENNReal.add_div]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    sum_flipTries hn hok (fun p => G (some p, R)), ← validTries, ← add_assoc, ← ENNReal.add_div,
    ← two_mul, Finset.sum_const, nsmul_eq_mul]
  simp only [ENNReal.div_eq_inv_mul]
  push_cast
  ring

theorem mix_div_add (hn : 0 < n) (hok : RepOk n e c) (S : ℝ≥0∞)
    (hS : (validTries n e c).card = 0 → S = 0) :
    2 * S / (n - 1 + 1 : ℕ) + failProb n e c * (S / (validTries n e c).card) =
      S / (validTries n e c).card := by
  by_cases hv : (validTries n e c).card = 0
  · simp [hS hv]
  · have hv' : ((validTries n e c).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv
    have hsplit : 2 * S / (n - 1 + 1 : ℕ) =
        2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) * (S / (validTries n e c).card) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      calc (↑(n - 1 + 1 : ℕ))⁻¹ * (2 * S)
          = (↑(n - 1 + 1 : ℕ))⁻¹ * (2 * ((validTries n e c).card * ((validTries n e c).card :
              ℝ≥0∞)⁻¹) * S) := by
            rw [ENNReal.mul_inv_cancel hv' (by simp), mul_one]
        _ = _ := by ring
    rw [hsplit, ← add_mul, add_comm, failProb_add hn hok, one_mul]

theorem avg_le_wp_sampleRep (hn : 0 < n) (hok : RepOk n e c) (Ψ : Fin (n - 1 + 1) → ℝ≥0∞)
    (G : Option (ℕ × ℕ) × ℕ → ℝ≥0∞)
    (ε₀ M : ℝ≥0∞) (hΨ : ∀ x ∈ validTries n e c, ∀ t, Ψ x ≤ G (some (x.val, repOf n e c x.val), t) + ε₀)
    (hM : ∀ x ∈ validTries n e c, Ψ x ≤ M) (h0 : M ≤ G (none, 0)) (t : ℕ) :
    (∑ x ∈ validTries n e c, Ψ x) / (validTries n e c).card ≤
      wp (sampleRep n e c t) G + ε₀ := by
  set S := ∑ x ∈ validTries n e c, Ψ x
  have hS0 : (validTries n e c).card = 0 → S = 0 := fun h => by
    simp [S, Finset.card_eq_zero.1 h]
  induction t with
  | zero =>
    have hSM : S / (validTries n e c).card ≤ M := by
      by_cases hv : (validTries n e c).card = 0
      · simp [hS0 hv]
      · refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hM
    simp only [sampleRep, wp_pure]
    exact (hSM.trans h0).trans le_self_add
  | succ t ih =>
    rw [wp_sampleRep_succ hn hok]
    have hsum : 2 * S / (n - 1 + 1 : ℕ) ≤
        2 * (∑ x ∈ validTries n e c, G (some (x.val, repOf n e c x.val), t)) / (n - 1 + 1 : ℕ) +
          2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) * ε₀ := by
      calc 2 * S / (n - 1 + 1 : ℕ) ≤ 2 * (∑ x ∈ validTries n e c,
            (G (some (x.val, repOf n e c x.val), t) + ε₀)) / (n - 1 + 1 : ℕ) := by
            gcongr 2 * ?_ / _
            exact Finset.sum_le_sum fun x hx => hΨ x hx t
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp only [ENNReal.div_eq_inv_mul]
          ring
    calc S / (validTries n e c).card
        = 2 * S / (n - 1 + 1 : ℕ) + failProb n e c * (S / (validTries n e c).card) :=
          (mix_div_add n e c hn hok S hS0).symm
      _ ≤ 2 * (∑ x ∈ validTries n e c, G (some (x.val, repOf n e c x.val), t)) / (n - 1 + 1 : ℕ) +
          2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ) * ε₀ +
          failProb n e c * (wp (sampleRep n e c t) G + ε₀) := by gcongr
      _ = 2 * (∑ x ∈ validTries n e c, G (some (x.val, repOf n e c x.val), t)) / (n - 1 + 1 : ℕ) +
          failProb n e c * wp (sampleRep n e c t) G +
          (failProb n e c + 2 * ((validTries n e c).card : ℝ≥0∞) / (n - 1 + 1 : ℕ)) * ε₀ := by
          ring
      _ = _ := by rw [failProb_add hn hok, one_mul]

theorem sum_validTries_eq (hn : 0 < n) (hb : 8 ≤ bits n - 1)
    (hinj : ∀ x < n, ∀ x' < n, repOf n e c x = repOf n e c x' → x = x') (φ : ℕ → ℝ≥0∞) :
    ∑ x ∈ validTries n e c, φ (repOf n e c x.val) =
      ∑ j : Fin (2 ^ (bits n - 1 - 8)), φ (256 * j.val + 0xbc) := by
  classical
  have hle := two_pow_bits_le hn
  have hm : 2 ^ (bits n - 1) = 256 * 2 ^ (bits n - 1 - 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega
  set V : Finset ℕ := (Finset.range n).filter fun y => validRep n y = true
  have hinjOn : Set.InjOn (fun x : Fin (n - 1 + 1) => repOf n e c x.val) (validTries n e c) := by
    intro x _ x' _ h
    exact Fin.ext (hinj x.val (by omega) x'.val (by omega) h)
  have hjinj : Function.Injective fun j : Fin (2 ^ (bits n - 1 - 8)) => 256 * j.val + 0xbc := by
    intro j j' h; ext; simp only at h; omega
  have hV : V = Finset.univ.image fun j : Fin (2 ^ (bits n - 1 - 8)) => 256 * j.val + 0xbc := by
    ext y
    simp only [V, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and, validRep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨-, hy, hy'⟩
      exact ⟨⟨y / 256, by omega⟩, by simp only; omega⟩
    · rintro ⟨j, rfl⟩
      have := j.isLt
      omega
  have himg : (validTries n e c).image (fun x => repOf n e c x.val) = V := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [Finset.mem_image, validTries, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [V, Finset.mem_filter, Finset.mem_range]
      exact ⟨by unfold repOf; exact Nat.mod_lt _ hn, hx⟩
    · rw [Finset.card_image_of_injOn hinjOn, card_validTries hn hinj, card_validRep hn hb, hV,
        Finset.card_image_of_injective _ hjinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_image (f := φ) hinjOn, himg, hV,
    Finset.sum_image fun j _ j' _ h => hjinj h]

theorem card_validTries_eq (hn : 0 < n) (hb : 8 ≤ bits n - 1)
    (hinj : ∀ x < n, ∀ x' < n, repOf n e c x = repOf n e c x' → x = x') :
    (validTries n e c).card = 2 ^ (bits n - 1 - 8) := by
  rw [card_validTries hn hinj, card_validRep hn hb]

end Rep

section Prog

variable {L : ℕ} {n : ℕ} (e c : ℕ)

theorem ale_prog (hn : 0 < n) (hL : 0 < L) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n) {salt : List UInt8}
    (hsalt : salt.length = L)
    (hok : RepOk n e c)
    {α β : Type} (F₁ : ℕ → Vector UInt8 L × List (List UInt8 × Vector UInt8 L) → ProbComp α)
    (Fo : Option (ℕ × ℕ) × ℕ → ProbComp β)
    (F₂ : ℕ → ℕ → ℕ → Vector UInt8 L × List (List UInt8 × Vector UInt8 L) → ProbComp β)
    (hFo : ∀ x y t, Fo (some (x, y), t) = program L n y salt >>= F₂ x y t)
    (Esc : β → Prop) (hFo0 : ∀ b ∈ support (Fo (none, 0)), Esc b)
    (Rel : α → β → Prop) (ε₀ : ℝ≥0∞) (t : ℕ)
    (hrel : ∀ x : Fin (n - 1 + 1), validRep n (repOf n e c x.val) = true → ∀ t,
      ∀ o ∈ support (program L n (repOf n e c x.val) salt),
        ALe (F₁ (repOf n e c x.val) o) (F₂ x.val (repOf n e c x.val) t o)
          (fun a b => Esc b ∨ Rel a b) ε₀) :
    ALe (($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L (mgfBlocks L n) >>=
        fun bs => F₁ (os2ip (Program.emOf L n salt h bs)) (h, blockEntries h bs))
      (sampleRep n e c t >>= Fo) (fun a b => Esc b ∨ Rel a b) ε₀ := by
  have hb : 8 ≤ bits n - 1 := by omega
  refine ALe.of_le_one fun g₁ g₂ h1 h2 h12 => ?_
  set Ψ : ℕ → Vector UInt8 L × List (List UInt8 × Vector UInt8 L) → ℝ≥0∞ :=
    fun y o => wp (F₁ y o) g₁
  set G : Option (ℕ × ℕ) × ℕ → ℝ≥0∞ := fun o => wp (Fo o) g₂
  set M : ℝ≥0∞ := ⨆ a, g₁ a
  have hΨM : ∀ y o, Ψ y o ≤ M := fun y o => wp_le_const_of_support _ fun a _ => le_iSup g₁ a
  have hG0 : M ≤ G (none, 0) := by
    calc M = wp (Fo (none, 0)) (fun _ => M) := (wp_const _ _).symm
      _ ≤ G (none, 0) := wp_mono_of_support _ fun b hb =>
        iSup_le fun a => h12 a b (Or.inl (hFo0 b hb))
  have hleft : wp (($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L (mgfBlocks L n) >>=
        fun bs => F₁ (os2ip (Program.emOf L n salt h bs)) (h, blockEntries h bs)) g₁ =
      (∑ j : Fin (2 ^ (bits n - 1 - 8)), wp (program L n (256 * j.val + 0xbc) salt)
        (Ψ (256 * j.val + 0xbc))) / (2 ^ (bits n - 1 - 8) : ℕ) := by
    have e1 : wp (($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L (mgfBlocks L n) >>=
        fun bs => F₁ (os2ip (Program.emOf L n salt h bs)) (h, blockEntries h bs)) g₁ =
        wp (($ᵗ Vector UInt8 L : ProbComp _) >>= fun h => sampleBlocks L (mgfBlocks L n) >>=
          fun bs => pure (os2ip (Program.emOf L n salt h bs), h, blockEntries h bs))
          (fun p => Ψ p.1 p.2) := by
      simp only [wp_bind, wp_pure, Ψ]
    rw [e1, ← wp_congr_of_evalDistEq (Program.dist_rep hL hbits hsalt)]
    simp only [wp_bind, wp_pure]
    rw [wp_uniform_avg, Fintype.card_fin]
  have hright : wp (sampleRep n e c t >>= Fo) g₂ = wp (sampleRep n e c t) G := by
    rw [wp_bind]
  rw [hleft, hright]
  have hcard := card_validTries_eq n e c hn hb hok.inj
  have hsum := sum_validTries_eq n e c hn hb hok.inj
    (fun y => wp (program L n y salt) (Ψ y))
  rw [← hsum, ← hcard]
  refine avg_le_wp_sampleRep n e c hn hok _ G ε₀ M (fun x hx t' => ?_)
    (fun x _ => wp_le_const_of_support _ fun o _ => hΨM _ o) hG0 t
  simp only [validTries, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [G, hFo, wp_bind]
  refine (wp_mono_of_support _ fun o ho => hrel x hx t' o ho g₁ g₂ h1 h12).trans_eq ?_
  rw [wp_add, wp_const]

end Prog

end RsaPss.Proofs.Euf
