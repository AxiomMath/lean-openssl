module

public import RsaPss.Assumption
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Euf.Reduce
import all RsaPss.Proofs.Euf.Bridge
import all RsaPss.Proofs.Key
import all RsaVerify

open OracleSpec OracleComp OracleComp.ProgramLogic
open scoped ENNReal
open Spec.Notation Spec.Modarith Spec.RsaVerify

namespace RsaPss.Proofs.Euf

open Reduction

@[expose] public noncomputable def gameError (L qS qH B : Nat) : ℝ≥0∞ :=
  let qReal := qH + qS * (B + 2) + (B + 3)
  let qProg := qH + 2 * qS
  let loss := qReal.choose 2 + (qH + qS + 2) * (qProg + B + 2) + 2 * qS * qProg + 1
  (loss : ℝ≥0∞) / 2 ^ (8 * L)

theorem loss_arith (L qS qH B : ℕ) (f : ℝ≥0∞) (hf : f ≤ 1 / 2 ^ (8 * L)) :
    let A := qH + qS * (B + 2) + (B + 3)
    let N := qH + 2 * qS
    let T := N + B + 2
    (A.choose 2 : ℝ≥0∞) / 2 ^ (8 * L) + ((((qH + qS + 2) * T : ℕ) : ℝ≥0∞) / 2 ^ (8 * L) +
      (qS * (2 * ((N : ℝ≥0∞) / 2 ^ (8 * L))) + f)) ≤ gameError L qS qH B := by
  intro A N T
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hf))).trans_eq ?_
  change _ = ((A.choose 2 + (qH + qS + 2) * T + 2 * qS * N + 1 : ℕ) : ℝ≥0∞) / 2 ^ (8 * L)
  simp only [ENNReal.div_eq_inv_mul]
  push_cast
  ring

section Key

variable {L : ℕ} (hL : 0 < L) {G : ProbComp RsaKey} (adv : SignatureAlg.UnforgeableAdversary (scheme L G))
  {n e d p q : ℕ} (hpP : p.Prime) (hqP : q.Prime) (hpq : p ≠ q) (hnpq : n = p * q)
  (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1)
  (hok : publicKeyOk n e = true) (hbits : 8 * (2 * L + 2) - 6 ≤ bits n)
  (qS qH : ℕ) (hQ : queryBound (adv.main ⟨n, e⟩) qS qH)

include hL hpP hqP hpq hnpq hed hok hbits hQ in
theorem game1_le {x₀ : ℕ} (hx₀ : x₀ < n) :
    Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z] ≤
      Pr{let r ← pssReduction L adv.main qS qH ⟨n, e⟩ (Nat.powMod x₀ e n)}[r = x₀] +
        gameError L qS qH (mgfBlocks L n) := by
  classical
  have hbn : 8 * (2 * L + 2) - 6 ≤ bits n := hbits
  have hn : 0 < n := by rw [hnpq]; exact Nat.mul_pos hpP.pos hqP.pos
  have hinv : ∀ x < n, Nat.powMod (Nat.powMod x e n) d n = x := fun x hx => by
    subst hnpq; exact powMod_powMod_of_rsa hpP hqP hpq hed hx
  set yStar := Nat.powMod x₀ e n with hyStar
  have hyn : yStar < n := by rw [hyStar, Nat.powMod_def]; exact Nat.mod_lt _ hn
  have hG1 : Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z] ≤ 1 :=
    prEvent_le_one _
  have hnL := hn_of_bits hbn
  have he : e ≠ 0 := by rintro rfl; simp at hed
  unfold pssReduction
  by_cases h0 : yStar = 0
  ·
    have h00 : Nat.powMod 0 e n = 0 := by rw [Nat.powMod_def, zero_pow he, Nat.zero_mod]
    have hx0 : x₀ = 0 := by
      calc x₀ = Nat.powMod yStar d n := (hinv x₀ hx₀).symm
        _ = Nat.powMod (Nat.powMod 0 e n) d n := by rw [h00, h0]
        _ = 0 := hinv 0 hn
    rw [ite_eq_left h0]
    have : Pr{let r ← (pure 0 : ProbComp ℕ)}[r = x₀] = 1 := by simp [hx0]
    rw [this]
    exact hG1.trans le_self_add
  rw [ite_eq_right h0]
  by_cases hg : Nat.gcd yStar n ≠ 1
  ·
    rw [ite_eq_left hg]
    have hinvf : invertByFactor n e (Nat.gcd yStar n) yStar = x₀ := by
      subst hnpq
      exact invertByFactor_gcd hpP hqP hpq hed hx₀ h0 hyn hg
    have : Pr{let r ← (pure (invertByFactor n e (Nat.gcd yStar n) yStar) : ProbComp ℕ)}[r = x₀] = 1 := by
      simp [hinvf]
    rw [this]
    exact hG1.trans le_self_add
  rw [ite_eq_right hg]
  have hunit : Nat.gcd yStar n = 1 := not_not.1 hg
  set tries := tryBudget (8 * L) (qH + 2 * qS + 2)
  have hred : (do
      let ((_, signature), T, _) ← simRun L n e yStar tries adv.main
      return extract n e yStar signature T) =
      (fun w => extract n e yStar w.1.2 w.2.1) <$> simRun L n e yStar tries adv.main := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hred, prEvent_map]
  let B := mgfBlocks L n
  let A := qH + qS * (B + 2) + (B + 3)
  let N := qH + 2 * qS
  let T := N + B + 2
  have hcoll := prEvent_coll_game1 n d hL hnL adv e qS qH hQ
  have hbad := prEvent_bad_game3 n d hL hnL adv e qS qH hQ T le_rfl
  have hred3 := game3_le_simRun n e d yStar hL hbn adv hpP hqP hpq hnpq hed hok hx₀ rfl hunit
    tries qS qH hQ N le_rfl
  have h2n : 2 < n := two_lt_of_bits hn (by omega)
  have hokY := repOk_of h2n (Program.odd_of_publicKeyOk hok) hinv hunit
  have hok1 := repOk_of h2n (Program.odd_of_publicKeyOk hok) hinv (c := 1) (by simp)
  have hfY : TryOk n e yStar := ⟨hn, hokY, failProb_le hn (by omega) hokY⟩
  have hf1 : TryOk n e 1 := ⟨hn, hok1, failProb_le hn (by omega) hok1⟩
  have hout := prEvent_noTries_simRun n e yStar hfY hf1 (budgetRate_ne_top (8 * L)
    (qH + 2 * qS + 2)) hL tries qS qH adv.main hQ
  have hpot := pot_tryBudget_le (8 * L) (qH + 2 * qS + 2)
  have hor : Pr{let w ← simRun L n e yStar tries adv.main}[extract n e yStar w.1.2 w.2.1 = x₀ ∨
      noTries w.2] ≤ Pr{let w ← simRun L n e yStar tries adv.main}[extract n e yStar w.1.2 w.2.1 = x₀] +
        Pr{let w ← simRun L n e yStar tries adv.main}[noTries w.2] := prEvent_or_le _ _ _
  have hswap : Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z ∧ ¬ Coll z] =
      Pr{let z ← game (g3O n d) adv ⟨n, e⟩}[Win z ∧ ¬ Coll z] := by
    rw [← outerB_lazy_signEager n d hnL]
    have hsw := game_swap (mgfBlocks L n) (signEager n d) adv ⟨n, e⟩
    let P : Out L × List (List UInt8 × Vector UInt8 L) → Prop := fun y =>
      (y.1.2.2.1 = true ∧ y.1.1 ∉ y.2.map Prod.fst) ∧ ¬ ∃ q ∈ y.2, q.1 ≠ y.1.1 ∧ q.2 = y.1.2.2.2
    have h1 := hsw.prEvent_eq P
    simp only [prEvent_map] at h1
    exact h1.symm
  have hsplit : Pr{let z ← game (g3O n d) adv ⟨n, e⟩}[Win z ∧ ¬ Coll z] ≤
      Pr{let z ← game (g3O n d) adv ⟨n, e⟩}[z.2.bad = true] +
        Pr{let z ← game (g3O n d) adv ⟨n, e⟩}[Good3 z] :=
    (prEvent_le_prEvent_add_prEvent_and_not _ _ _).trans (add_le_add le_rfl
      (prEvent_mono _ _ _ fun z hz => ⟨hz.1.1, hz.1.2, by simpa using hz.2⟩))
  have harith := loss_arith L qS qH B _ (hout.trans hpot)
  calc Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z]
      ≤ Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Coll z] +
        Pr{let z ← game (outerB hashLazy progLazy (signLazy n d)) adv ⟨n, e⟩}[Win z ∧ ¬ Coll z] :=
        prEvent_le_prEvent_add_prEvent_and_not _ _ _
    _ ≤ (A.choose 2 : ℝ≥0∞) / 2 ^ (8 * L) +
        ((((qH + qS + 2) * T : ℕ) : ℝ≥0∞) / 2 ^ (8 * L) +
          ((Pr{let w ← simRun L n e yStar tries adv.main}[extract n e yStar w.1.2 w.2.1 = x₀] +
            Pr{let w ← simRun L n e yStar tries adv.main}[noTries w.2]) +
            qS * (2 * ((N : ℝ≥0∞) / 2 ^ (8 * L))))) := by
        rw [hswap]
        gcongr
        exact hsplit.trans (add_le_add hbad (hred3.trans (add_le_add hor le_rfl)))
    _ = Pr{let w ← simRun L n e yStar tries adv.main}[extract n e yStar w.1.2 w.2.1 = x₀] +
        ((A.choose 2 : ℝ≥0∞) / 2 ^ (8 * L) +
        ((((qH + qS + 2) * T : ℕ) : ℝ≥0∞) / 2 ^ (8 * L) +
            (qS * (2 * ((N : ℝ≥0∞) / 2 ^ (8 * L))) +
              Pr{let w ← simRun L n e yStar tries adv.main}[noTries w.2]))) := by ring
    _ ≤ _ := add_le_add le_rfl harith

end Key

theorem gameError_mono (L qS qH : ℕ) {B B' : ℕ} (h : B ≤ B') :
    gameError L qS qH B ≤ gameError L qS qH B' := by
  simp only [gameError]
  gcongr

theorem mgfBlocks_le {L n m : ℕ} (h : bits n ≤ m) :
    mgfBlocks L n ≤ ⌈(⌈(m - 1) / 8⌉ - L - 1) / L⌉ := by
  unfold mgfBlocks maskLen emLen Spec.ceilDiv
  apply Nat.div_le_div_right
  have := Nat.div_le_div_right (c := 8) (show bits n - 1 + 8 - 1 ≤ m - 1 + 8 - 1 by omega)
  omega

theorem euf_key {L : ℕ} (hL : 0 < L) (key : RsaKey) (hok : publicKeyOk key.n key.e = true)
    (hbits : 8 * (2 * L + 2) - 6 ≤ bits key.n) {G : ProbComp RsaKey}
    (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (qS qH : ℕ)
    (hQ : queryBound (adv.main key.publicKey) qS qH) :
    Pr{let b ← (simulateQ (hashSpec L).romImpl (expKey G adv key.n key.e key.d)).run' ∅}[b = true] ≤
      rsaAdvantageAt key (pssReduction L adv.main qS qH) +
        gameError L qS qH (mgfBlocks L key.n) := by
  classical
  rw [← prEvent_game1]
  let n := key.n
  let e := key.e
  have hrsa : rsaAdvantageAt key (pssReduction L adv.main qS qH) =
      wp ($[0..n - 1] : ProbComp _) (fun x =>
        Pr{let r ← pssReduction L adv.main qS qH ⟨n, e⟩ (Nat.powMod x.val e n)}[r = x.val]) := by
    rw [rsaAdvantageAt, ← prEvent_eq_evalDist_singleton, prEvent_eq_wp_indicator, wp_bind]
    congr 1; funext x
    simp only [wp_bind, wp_pure]
    rw [prEvent_eq_wp_indicator]
    congr 1; funext r
    simp
  rw [hrsa, add_comm, ← wp_const ($[0..n - 1] : ProbComp _)
    (Pr{let z ← game (outerB hashLazy progLazy (signLazy n key.d)) adv ⟨n, e⟩}[Win z])]
  refine wp_le_const_add_of_support _ fun x _ => ?_
  rw [add_comm]
  exact game1_le (x₀ := x.val) hL adv key.primeP.1 key.primeQ.1 key.distinct rfl
    (privateExponent_spec key) hok hbits qS qH hQ
    (lt_of_lt_of_eq x.isLt (Nat.sub_add_cancel (modulus_pos key)))

end RsaPss.Proofs.Euf
