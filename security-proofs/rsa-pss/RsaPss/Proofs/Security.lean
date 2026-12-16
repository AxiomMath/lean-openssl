module

public import RsaPss.Assumption
public import RsaPss.Signer
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import RsaPss.Proofs.Forger
public import RsaPss.Proofs.PM
public import RsaPss.Proofs.Compile.Main
import RsaPss.Proofs.Compile.Size
import RsaPss.Proofs.Compile.Calls
import RsaPss.Proofs.Inverter
import RsaPss.Proofs.Machine.Size
import all RsaPss.Proofs.Reduction
import all RsaPss.Proofs.Machine.Correct
import all RsaPss.Proofs.Machine.Price
import all RsaPss.Proofs.Refinement
import all RsaPss.Proofs.Complete
import all RsaPss.Proofs.Euf.Main
import all RsaPss.Proofs.Key
import all RsaVerify
import all CeilDiv
import all IntegerEncoding
import IntegerEncodingTheorems
import Mathlib.Data.Nat.Sqrt

open OracleSpec OracleComp OracleComp.ProgramLogic Spec.Notation
open scoped ENNReal

namespace RsaPss.Proofs

set_option linter.constructorNameAsVariable false

def reduction (L qS qH : Nat) : Machine.Prog := Compile.compileProg (Inverter.prog L qS qH)

theorem machine_size (L qS qH : Nat) :
    let tries := Reduction.tryBudget (8 * L) (qH + 2 * qS + 2)
    (reduction L qS qH).size ≤
      3490 + ⌈Spec.Modarith.bits L / 8⌉ + ⌈Spec.Modarith.bits tries / 8⌉ := by
  intro tries
  rw [reduction, Compile.size_prog]
  exact Nat.add_le_add_right (Nat.add_le_add_right (by norm_num) _) _

theorem coupled (L qS qH : Nat) (adv : Forger L) (n e y : Nat) :
    Machine.Coupled (Machine.run (reduction L qS qH) (Compile.toMachineAdversary adv) [.num n, .num e, .num y])
      (PM.run L (Inverter.prog L qS qH) adv ⟨n, e⟩ y)
      (fun a b => a.1.toNat = b.1 ∧ a.2.cost ≤ b.2.cost + 8 * a.2.io ∧ b.2.io ≤ a.2.io) :=
  Compile.run_coupled _ rfl rfl rfl rfl adv n e y

theorem rsaAdvantage_congr {G : ProbComp RsaKey} {inv inv' : Inverter}
    (h : ∀ pk y, inv pk y =ᵈ inv' pk y) : rsaAdvantage G inv = rsaAdvantage G inv' := by
  unfold rsaAdvantage
  rw [EvalDistEq.evalDist_eq (EvalDistEq.bind_right _ fun p => EvalDistEq.bind_right _ fun x =>
    (h _ _).bind_left _)]

theorem rsaAdvantage_machine (G : ProbComp RsaKey) (L qS qH : Nat) (adv : Forger L) :
    rsaAdvantage G (fun pk y => (·.1.toNat) <$>
        Machine.run (reduction L qS qH) (Compile.toMachineAdversary adv) [.num pk.n, .num pk.e, .num y]) =
      rsaAdvantage G (fun pk y => Prod.fst <$> PM.run L (Inverter.prog L qS qH) adv pk y) :=
  rsaAdvantage_congr fun pk y => by
    obtain ⟨n, e⟩ := pk
    exact (coupled L qS qH adv n e y).dist fun _ _ h => h.1

set_option maxHeartbeats 1000000 in
theorem machine_cost' {L : Nat} (adv : Forger L) (qS qH : Nat) (n e y C D : Nat)
    (h : ∀ out ∈ support (PM.run L (Inverter.prog L qS qH) adv ⟨n, e⟩ y),
      out.2.cost ≤ C + D * out.2.io) :
    ∀ out ∈ support (Machine.run (reduction L qS qH) (Compile.toMachineAdversary adv)
        [.num n, .num e, .num y]),
      out.2.cost ≤ C + (D + 8) * out.2.io := by
  intro out hout
  have hcp := (coupled L qS qH adv n e y).exists_right out hout
  rcases hcp with ⟨b, hb, -, hc, hio⟩
  generalize PM.run L (Inverter.prog L qS qH) adv ⟨n, e⟩ y = m at h hb
  have h1 := h b hb
  have h2 := Nat.mul_le_mul_left D hio
  clear hout hb h
  rw [Nat.add_mul]
  omega

theorem machine_cost {L : Nat} (hL : 0 < L) (adv : Forger L) (qS qH : Nat)
    (hQ : ∀ pk, (adv pk).IsQueryBoundP (·.isRight) qS ∧
      (adv pk).IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH)
    (key : RsaKey) {y : Nat} (hy : y < key.n) :
    let T := Inverter.tries L qS qH
    let W := Mach.costW L key.n T
    ∀ out ∈ support (Machine.run (reduction L qS qH) (Compile.toMachineAdversary adv)
        [.num key.n, .num key.e, .num y]),
      out.2.calls ≤ 1 ∧
      out.2.cost ≤ T * Mach.tryPriceBits key.n key.e W +
        2 ^ 13 * (qH + 2 * qS + 1) * (Reduction.mgfBlocks L key.n + 1) * W + 2 ^ 12 * W ^ 3 +
        2 ^ 6 * out.2.io := by
  intro T W
  have hC := Mach.run_cost_bits hL (modulus_pos key) key.range.2 hy qS qH adv (hQ _)
  exact fun out hout => ⟨Compile.calls_compileProg _ _ _ out hout,
    machine_cost' adv qS qH key.n key.e y _ 56 hC out hout⟩

private theorem tries_le (L qS qH : Nat) :
    Inverter.tries L qS qH ≤ 768 * (qH + 2 * qS + 8 * L + 6) := by
  unfold Inverter.tries
  have hs := Nat.sqrt_le' (8 * L * 7 / 10)
  have ha := Nat.sqrt_le' (qH + 2 * qS + 2)
  generalize Nat.sqrt (8 * L * 7 / 10) = s at hs ⊢
  generalize Nat.sqrt (qH + 2 * qS + 2) = a at ha ⊢
  have hs' : s ^ 2 ≤ 8 * L := le_trans hs (by omega)
  have h1 : (((s + a + 2) ^ 2 : Nat) : ℤ) ≤ ((3 * (s ^ 2 + a ^ 2 + 4) : Nat) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((s : ℤ) - a), sq_nonneg ((s : ℤ) - 2), sq_nonneg ((a : ℤ) - 2)]
  have h2 := Int.ofNat_le.mp h1
  nlinarith

private theorem bits_tries_le {L : Nat} (hL : 0 < L) (qS qH : Nat) :
    Spec.ceilDiv (Spec.Modarith.bits (Inverter.tries L qS qH)) 8 ≤
      Spec.ceilDiv (Spec.Modarith.bits (qH + qS + L)) 8 + 2 := by
  have hT := tries_le L qS qH
  have hm := (Spec.Modarith.bits_le_iff (qH + qS + L) _).1 le_rfl
  generalize Spec.Modarith.bits (qH + qS + L) = m at hm ⊢
  have hlt : Inverter.tries L qS qH < 2 ^ (m + 14) := by
    rw [pow_add]
    calc Inverter.tries L qS qH ≤ 10752 * (qH + qS + L) := by omega
      _ < 2 ^ m * 2 ^ 14 := by omega
  have := (Spec.Modarith.bits_le_iff _ _).2 hlt
  unfold Spec.ceilDiv
  omega

theorem mulModPrice_le_sq {nb w : Nat} (h : nb ≤ w) :
    MulPow.mulModPrice nb nb ≤ 3 * (w + 1) ^ 2 := by
  unfold MulPow.mulModPrice
  have := Nat.mul_le_mul (show nb + 1 ≤ w + 1 by omega) (show nb + 1 ≤ w + 1 by omega)
  have := Nat.mul_le_mul (show 2 * nb + 1 ≤ 2 * (w + 1) by omega) (show nb + 1 ≤ w + 1 by omega)
  nlinarith

private theorem cost_general {T P L be pc nb B W w io : Nat}
    (hT : T ≤ 768 * (P + 8 * L + 6)) (hbe : 2 ≤ be) (hpc : pc ≤ be) (hnb : nb + 13 ≤ w)
    (hB : B + 1 ≤ w) (hW : W ≤ w) :
    T * (max 1 (pc + (be - 1)) * MulPow.mulModPrice nb nb + be * (4 * nb + 9) + 64 * W) +
        2 ^ 13 * (P + 1) * (B + 1) * W + 2 ^ 12 * W ^ 3 + 2 ^ 6 * io ≤
      2 ^ 10 * (P + 8 * L + 8) * (6 * (be + 3) * (w + 1) ^ 2) + 2 ^ 12 * w ^ 3 + 2 ^ 6 * io := by
  have hm := mulModPrice_le_sq (show nb ≤ w by omega)
  have hmax : max 1 (pc + (be - 1)) ≤ 2 * be - 1 := by omega
  generalize hY : (w + 1) ^ 2 = Y at hm ⊢
  have hY1 : 4 * w + 9 ≤ 2 * Y := by rw [← hY]; nlinarith
  have hYw : 4 * w ≤ Y := by rw [← hY]; nlinarith
  have hK : max 1 (pc + (be - 1)) * MulPow.mulModPrice nb nb + be * (4 * nb + 9) + 64 * W ≤
      (2 * be - 1) * (3 * Y) + 2 * be * Y + 16 * Y := by
    have h1 := Nat.mul_le_mul hmax hm
    have h2 := Nat.mul_le_mul_left be (show 4 * nb + 9 ≤ 2 * Y by omega)
    have h3 : 64 * W ≤ 16 * Y := by omega
    have e : be * (2 * Y) = 2 * be * Y := by ring
    omega
  have hBW : (B + 1) * W ≤ Y := by rw [← hY]; nlinarith
  have h3 : T * (max 1 (pc + (be - 1)) * MulPow.mulModPrice nb nb + be * (4 * nb + 9) + 64 * W) ≤
      768 * (P + 8 * L + 6) * ((2 * be - 1) * (3 * Y) + 2 * be * Y + 16 * Y) :=
    Nat.mul_le_mul hT hK
  have h2 : 2 ^ 13 * (P + 1) * (B + 1) * W ≤ 2 ^ 13 * (P + 8 * L + 6) * Y := by
    calc 2 ^ 13 * (P + 1) * (B + 1) * W = 2 ^ 13 * (P + 1) * ((B + 1) * W) := by ring
      _ ≤ 2 ^ 13 * (P + 8 * L + 6) * Y := by gcongr <;> omega
  have h4 : W ^ 3 ≤ w ^ 3 := by gcongr
  obtain ⟨X, hX⟩ : ∃ X, X = P + 8 * L + 6 := ⟨_, rfl⟩
  rw [← hX] at h2 h3
  have e3 : P + 8 * L + 8 = X + 2 := by omega
  rw [e3]
  have hk : 3 * ((2 * be - 1) * (3 * Y) + 2 * be * Y + 16 * Y) + 32 * Y + Y = 4 * (6 * (be + 3) * Y) := by
    obtain ⟨c, rfl⟩ : ∃ c, be = c + 1 := ⟨be - 1, by omega⟩
    rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]; ring
  generalize (2 * be - 1) * (3 * Y) + 2 * be * Y + 16 * Y = K at h3 hk
  generalize 6 * (be + 3) * Y = Z at hk ⊢
  have h6 : 768 * X * K + 2 ^ 13 * X * Y ≤ 2 ^ 10 * (X + 2) * Z := by
    have e4 : 768 * X * K + 2 ^ 13 * X * Y = 256 * X * (3 * K + 32 * Y) := by ring
    have e5 : 2 ^ 10 * (X + 2) * Z = 256 * X * (4 * Z) + 2048 * Z := by ring
    rw [e4, e5]
    have := Nat.mul_le_mul_left (256 * X) (show 3 * K + 32 * Y ≤ 4 * Z by omega)
    omega
  omega

theorem evalDist_bind_true {α : Type} (oa : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[oa >>= f] {true} = wp oa (fun a => 𝒟[f a] {true}) := by
  simp only [← prEvent_eq_evalDist_singleton, prEvent_eq_wp_indicator, wp_bind]

theorem advantage_eq {G : ProbComp RsaKey} {L : Nat}
    (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv =
      wp G (fun key =>
        Pr{let b ← (simulateQ (hashSpec L).romImpl (Euf.expKey G adv key.n key.e key.d)).run' ∅}[b = true]) := by
  have hexp : SignatureAlg.unforgeableExperiment adv =
      (liftM G : OracleComp (unifSpec + hashSpec L) _) >>= fun key =>
        Euf.expKey G adv key.n key.e key.d := by
    simp only [SignatureAlg.unforgeableExperiment, scheme, keyGen, liftM_bind, liftM_pure,
      bind_assoc, pure_bind, Euf.expKey]
    congr!
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.rom_evalDist, hexp,
    simulateQ_bind, roSim.run'_liftM_bind, evalDist_bind_true]
  simp only [prEvent_eq_evalDist_singleton]

theorem forgery_bound {G : ProbComp RsaKey} {L k : Nat}
    (hk : ∀ key ∈ support G, Spec.Modarith.bits key.n ≤ k) (hL : 0 < L)
    (adv : SignatureAlg.UnforgeableAdversary (scheme L G)) (qS qH : Nat)
    (hQ : ∀ pk, Euf.queryBound (adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv ≤
      rsaAdvantage G (fun pk y => Prod.fst <$> PM.run L (Inverter.prog L qS qH) adv.main pk y) +
      Euf.gameError L qS qH ⌈(⌈(k - 1) / 8⌉ - L - 1) / L⌉ := by
  rw [advantage_eq, rsaAdvantage, keyGen, bind_assoc]
  simp only [pure_bind]
  rw [evalDist_bind_true, add_comm]
  refine wp_le_const_add_of_support _ fun key hkey => ?_
  by_cases h : Spec.RsaVerify.publicKeyOk key.n key.e = true ∧
      8 * (2 * L + 2) - 6 ≤ Spec.Modarith.bits key.n
  · have hb := Euf.euf_key hL key h.1 h.2 adv qS qH (hQ _)
    rw [← Mach.rsaAdvantageAt_run, add_comm (rsaAdvantageAt _ _)] at hb
    exact hb.trans (add_le_add (Euf.gameError_mono L qS qH (Euf.mgfBlocks_le (hk key hkey))) le_rfl)
  · rw [rejected adv key.n key.e key.d (by
      rcases not_and_or.mp h with hok | hshort
      · exact Or.inl (Bool.eq_false_iff.mpr hok)
      · exact Or.inr (lt_of_not_ge hshort))]
    exact zero_le

private theorem loss_2048 (qS qH : Nat) :
    Euf.gameError 32 qS qH 7 ≤ ((qH + qS + 1) ^ 2 : Nat) / 2 ^ 250 := by
  have h : (qH + qS * 9 + 10).choose 2 + (qH + qS + 2) * (qH + 2 * qS + 7 + 2) +
      2 * qS * (qH + 2 * qS) + 1 ≤ 2 ^ 6 * (qH + qS + 1) ^ 2 := by
    rw [Nat.choose_two_right, show qH + qS * 9 + 10 - 1 = qH + qS * 9 + 9 by omega]
    nlinarith [Nat.div_mul_le_self ((qH + qS * 9 + 10) * (qH + qS * 9 + 9)) 2]
  rw [← ENNReal.mul_div_mul_left _ (2 ^ 250) (c := 2 ^ 6) (by norm_num) (by norm_num),
    ← pow_add]
  unfold Euf.gameError
  apply ENNReal.div_le_div_right
  exact_mod_cast h

example (qS qH : Nat) (hQ : qH + qS ≤ 2 ^ 128) :
    Euf.gameError 48 qS qH (Spec.ceilDiv (Spec.ceilDiv (2048 - 1) 8 - 48 - 1) 48) <
      1 / 2 ^ 123 := by
  let Q : Nat := 2 ^ 128
  have h : (qH + qS * 7 + 8).choose 2 + (qH + qS + 2) * (qH + 2 * qS + 5 + 2) +
      2 * qS * (qH + 2 * qS) + 1 < 2 ^ 261 := by
    refine lt_of_le_of_lt (b := (Q * 7 + 8).choose 2 + (Q + 2) * (2 * Q + 5 + 2) +
      2 * Q * (2 * Q) + 1) ?_ ?_
    · change qH + qS ≤ Q at hQ
      gcongr <;> omega
    · rw [Nat.choose_two_right]
      decide +kernel
  rw [← ENNReal.mul_div_mul_left 1 (2 ^ 123) (c := 2 ^ 261) (by norm_num) (by norm_num),
    mul_one, ← pow_add]
  unfold Euf.gameError
  apply (ENNReal.div_lt_div_iff_left (by norm_num) (by norm_num)).mpr
  exact_mod_cast h

private theorem tries_2048 {qS qH : Nat}
    (ht : Nat.sqrt (8 * 32 * 7 / 10) + Nat.sqrt (qH + 2 * qS + 2) + 2 =
      Nat.sqrt (qH + 2 * qS + 2) + 15) :
    Inverter.tries 32 qS qH ≤ 640 * (qH + qS + 451) := by
  unfold Inverter.tries
  rw [ht]
  have ha := Nat.sqrt_le' (qH + 2 * qS + 2)
  generalize Nat.sqrt (qH + 2 * qS + 2) = a at ha ⊢
  have h1 : ((256 * (a + 15) ^ 2 : Nat) : ℤ) ≤ ((320 * a ^ 2 + 288000 : Nat) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - 60)]
  have h2 := Int.ofNat_le.mp h1
  linarith

private theorem bits_tries_2048 {T Q : Nat} (hT : T ≤ 640 * (Q + 451)) (hQ : Q < 2 ^ 128) :
    Spec.ceilDiv (Spec.Modarith.bits T) 8 ≤ 18 := by
  have hlt : T < 2 ^ 144 := by
    calc T ≤ 640 * (Q + 451) := hT
      _ < 640 * (2 ^ 128 + 451) := by gcongr
      _ ≤ 2 ^ 144 := by norm_num
  have := (Spec.Modarith.bits_le_iff T 144).2 hlt
  unfold Spec.ceilDiv
  omega

private theorem cost_2048 {T P Q be pc nb B W io : Nat} (hT : T ≤ 640 * (Q + 451))
    (hP : P ≤ 2 * Q) (hbe : be ≤ 17) (hpc : pc ≤ be) (hnb : nb ≤ 256) (hB : B ≤ 7)
    (hW : W ≤ 314) :
    T * (max 1 (pc + (be - 1)) * MulPow.mulModPrice nb nb + be * (4 * nb + 9) + 64 * W) +
        2 ^ 13 * (P + 1) * (B + 1) * W + 2 ^ 12 * W ^ 3 + 2 ^ 6 * io ≤
      2 ^ 32 * (Q + 2 ^ 9) + 2 ^ 6 * io := by
  have hm : MulPow.mulModPrice nb nb ≤ 197890 := by
    have := MulPow.mulModPrice_mono2 (S := nb) (S' := 256) (sm := nb) (sm' := 256) hnb hnb
    exact this.trans (by decide)
  have h1 : max 1 (pc + (be - 1)) * MulPow.mulModPrice nb nb + be * (4 * nb + 9) + 64 * W ≤
      6568027 := by
    have := Nat.mul_le_mul (show max 1 (pc + (be - 1)) ≤ 33 by omega) hm
    have := Nat.mul_le_mul hbe (show 4 * nb + 9 ≤ 1033 by omega)
    omega
  have h2 : 2 ^ 13 * (P + 1) * (B + 1) * W ≤ 2 ^ 13 * (2 * Q + 1) * 8 * 314 := by
    gcongr
    omega
  have h3 := Nat.mul_le_mul hT h1
  have h4 : W ^ 3 ≤ 314 ^ 3 := by gcongr
  nlinarith

local notation "Bytes" => List UInt8

private theorem security_nat :
  ∃ verify : (L : Nat) → PublicKey → Bytes → Bytes → OracleComp (unifSpec + hashSpec L) Bool,
    (∀ (Hash : Spec.HashFunction) (pk : PublicKey) msg sig,
      simulateQ (unifFwdAnswerImpl (spec := hashSpec Hash.L) Hash.hash) (verify Hash.L pk msg sig) =
        pure (Spec.RsaVerify.pssVerify Hash pk.n pk.e msg sig Hash.L)) ∧

    (∀ (G : ProbComp RsaKey) (L : Nat), 0 < L →
      (∀ key ∈ support G, Spec.RsaVerify.publicKeyOk key.n key.e = true ∧
        2 * L + 2 ≤ ⌈(Spec.Modarith.bits key.n - 1) / 8⌉) →
      (⟨liftM (keyGen G), fun _ => pssSign, verify L⟩ :
        SignatureAlg (OracleComp (unifSpec + hashSpec L)) Bytes PublicKey SecretKey Bytes
        ).PerfectlyComplete (ProbCompRuntime.rom (hashSpec L))) ∧

    ∃ reduction : (L qSign qHash : Nat) → Machine.Prog,
      ∀ (G : ProbComp RsaKey) (L : Nat), 0 < L →
      ∀ (k : Nat), (∀ key ∈ support G, Spec.Modarith.bits key.n ≤ k) →
      let S : SignatureAlg (OracleComp (unifSpec + hashSpec L)) Bytes PublicKey SecretKey Bytes :=
        ⟨liftM (keyGen G), fun _ => pssSign, verify L⟩
      ∀ (adv : SignatureAlg.UnforgeableAdversary S) (qS qH : Nat),
        (∀ pk, (adv.main pk).IsQueryBoundP (·.isRight) qS ∧
          (adv.main pk).IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH) →
        let maskBlocks := ⌈(⌈(k - 1) / 8⌉ - L - 1) / L⌉
        let qReal := qH + qS * (maskBlocks + 2) + (maskBlocks + 3)
        let qProg := qH + 2 * qS
        let loss := qReal.choose 2 + (qH + qS + 2) * (qProg + maskBlocks + 2) + 2 * qS * qProg + 1
        let prog := reduction L qS qH
        SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv ≤
          rsaAdvantage G (fun pk y => (·.1.toNat) <$>
            Machine.run prog (Compile.toMachineAdversary adv.main) [.num pk.n, .num pk.e, .num y]) +
            (loss : ℝ≥0∞) / 2 ^ (8 * L) ∧
        let Q := qH + qS
        let w := ⌈k / 8⌉ + L + ⌈Spec.Modarith.bits (Q + L) / 8⌉ + 12
        prog.size ≤ 3500 + 2 * ⌈Spec.Modarith.bits (Q + L) / 8⌉ ∧
        (∀ key ∈ support G, ∀ y < key.n,
          let Tf := 6 * (Spec.Modarith.bits key.e + 3) * (w + 1) ^ 2
          ∀ out ∈ support (Machine.run prog (Compile.toMachineAdversary adv.main)
              [.num key.publicKey.n, .num key.publicKey.e, .num y]),
            out.2.calls ≤ 1 ∧
            out.2.cost ≤ 2 ^ 10 * (qProg + 8 * L + 8) * Tf + 2 ^ 12 * w ^ 3 + 2 ^ 6 * out.2.io) ∧

        (k = 2048 → L = 32 → Q < 2 ^ 128 →
          SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv ≤
            rsaAdvantage G (fun pk y => (·.1.toNat) <$>
              Machine.run prog (Compile.toMachineAdversary adv.main) [.num pk.n, .num pk.e, .num y]) +
              ((Q + 1) ^ 2 : Nat) / 2 ^ 250 ∧

          prog.size ≤ 3510 ∧
          ∀ key ∈ support G, key.e < 2 ^ 17 → ∀ y < key.n,
            ∀ out ∈ support (Machine.run prog (Compile.toMachineAdversary adv.main)
                [.num key.publicKey.n, .num key.publicKey.e, .num y]),
              out.2.calls ≤ 1 ∧
              out.2.cost ≤ 2 ^ 32 * (Q + 2 ^ 9) + 2 ^ 6 * out.2.io) := by
  refine ⟨fun L pk M S => pssVerifyWith hashQuery pk.n pk.e M S L, ?_, fun G L hL => complete G hL,
    reduction, ?_⟩
  · exact fun Hash pk M S => Refine.simulateQ_pssVerifyWith Hash _ (fun _ => rfl) pk.n pk.e M S Hash.L
  intro G L hL k hk S adv qS qH hQ
  have hf := forgery_bound (G := G) hk hL adv qS qH hQ
  rw [← rsaAdvantage_machine] at hf
  have hs := machine_size L qS qH
  have hbT := bits_tries_le hL qS qH
  have hc := fun key (hkey : key ∈ support G) y (hy : y < key.n) =>
    machine_cost hL adv.main qS qH hQ key hy
  refine ⟨hf, ?_, ?_, ?_⟩
  ·
    have hbL : Spec.ceilDiv (Spec.Modarith.bits L) 8 ≤ Spec.ceilDiv (Spec.Modarith.bits (qH + qS + L)) 8 := by
      have := Mach.bits_mono (show L ≤ qH + qS + L by omega)
      unfold Spec.ceilDiv
      omega
    exact hs.trans (by unfold Reduction.tryBudget at *; unfold Inverter.tries at hbT; omega)
  ·
    intro key hkey y hy Tf out hout
    obtain ⟨hcalls, hcost⟩ := hc key hkey y hy out hout
    refine ⟨hcalls, hcost.trans ?_⟩
    have hnb : Spec.ceilDiv (Spec.Modarith.bits key.n) 8 ≤ Spec.ceilDiv k 8 := by
      have := hk key hkey
      unfold Spec.ceilDiv
      omega
    have hB : Reduction.mgfBlocks L key.n + 1 ≤ Spec.ceilDiv k 8 + 1 := by
      have := Mach.mgfBlocks_le L key.n
      have := hk key hkey
      unfold Reduction.maskLen Reduction.emLen at *
      unfold Spec.ceilDiv at *
      omega
    have hbe : 2 ≤ Spec.Modarith.bits key.e := by
      by_contra h
      have := (Spec.Modarith.bits_le_iff key.e 1).1 (by omega)
      have := key.range.1
      omega
    unfold Mach.tryPriceBits
    refine cost_general (tries_le L qS qH) hbe (MulPow.popc_le_bits _) ?_ ?_ ?_
    · unfold Spec.ceilDiv at *; omega
    · unfold Spec.ceilDiv at *; omega
    · unfold Mach.costW; unfold Spec.ceilDiv at *; omega
  rintro rfl rfl hcap
  have ht : Nat.sqrt (8 * 32 * 7 / 10) + Nat.sqrt (qH + 2 * qS + 2) + 2 =
      Nat.sqrt (qH + 2 * qS + 2) + 15 := by
    rw [Nat.add_comm (Nat.sqrt (8 * 32 * 7 / 10)), Nat.add_assoc,
      show Nat.sqrt (8 * 32 * 7 / 10) + 2 = 15 by decide +kernel]
  have hT := tries_2048 (qS := qS) (qH := qH) ht
  have hb := bits_tries_2048 hT hcap
  refine ⟨hf.trans (add_le_add le_rfl (loss_2048 qS qH)), ?_, ?_⟩
  ·
    have h32 : Spec.ceilDiv (Spec.Modarith.bits 32) 8 = 1 := by decide +kernel
    unfold Reduction.tryBudget at hs
    unfold Inverter.tries at hb
    omega
  ·
    intro key hkey he y hy out hout
    obtain ⟨hcalls, hcost⟩ := hc key hkey y hy out hout
    refine ⟨hcalls, hcost.trans ?_⟩
    have hn := hk key hkey
    have hbe := (Spec.Modarith.bits_le_iff key.e 17).2 he
    have hB := Euf.mgfBlocks_le (L := 32) hn
    have hmb : Spec.ceilDiv (Spec.ceilDiv (2048 - 1) 8 - 32 - 1) 32 = 7 := by decide +kernel
    unfold Mach.tryPriceBits
    refine cost_2048 hT (by omega) hbe (MulPow.popc_le_bits _) ?_ (by omega) ?_
    · unfold Spec.ceilDiv; omega
    · unfold Mach.costW; unfold Spec.ceilDiv at *; omega

public theorem security :
  ∃ verify : (L : Nat) → PublicKey → Bytes → Bytes → OracleComp (unifSpec + hashSpec L) Bool,
    (∀ (Hash : Spec.HashFunction) (pk : PublicKey) msg sig,
      simulateQ (unifFwdAnswerImpl (spec := hashSpec Hash.L) Hash.hash) (verify Hash.L pk msg sig) =
        pure (Spec.RsaVerify.pssVerify Hash pk.n pk.e msg sig Hash.L)) ∧

    (∀ (G : ProbComp RsaKey) (L : ℕ+),
      (∀ key ∈ support G, Spec.RsaVerify.publicKeyOk key.n key.e = true ∧
        2 * L + 2 ≤ ⌈(Spec.Modarith.bits key.n - 1) / 8⌉) →
      (⟨liftM (keyGen G), fun _ => pssSign, verify L⟩ :
        SignatureAlg (OracleComp (unifSpec + hashSpec L)) Bytes PublicKey SecretKey Bytes
        ).PerfectlyComplete (ProbCompRuntime.rom (hashSpec L))) ∧

    ∃ reduction : (L qSign qHash : Nat) → Machine.Prog,
      ∀ (G : ProbComp RsaKey) (L : ℕ+),
      ∀ (k : Nat), (∀ key ∈ support G, Spec.Modarith.bits key.n ≤ k) →
      let S : SignatureAlg (OracleComp (unifSpec + hashSpec L)) Bytes PublicKey SecretKey Bytes :=
        ⟨liftM (keyGen G), fun _ => pssSign, verify L⟩
      ∀ (adv : SignatureAlg.UnforgeableAdversary S) (qS qH : Nat),
        (∀ pk, (adv.main pk).IsQueryBoundP (·.isRight) qS ∧
          (adv.main pk).IsQueryBoundP (fun q => q.elim Sum.isRight (fun _ => false)) qH) →
        let maskBlocks := ⌈(⌈(k - 1) / 8⌉ - L - 1) / L⌉
        let qReal := qH + qS * (maskBlocks + 2) + (maskBlocks + 3)
        let qProg := qH + 2 * qS
        let loss := qReal.choose 2 + (qH + qS + 2) * (qProg + maskBlocks + 2) + 2 * qS * qProg + 1
        let prog := reduction L qS qH
        SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv ≤
          rsaAdvantage G (fun pk y => (·.1.toNat) <$>
            Machine.run prog (Compile.toMachineAdversary adv.main) [.num pk.n, .num pk.e, .num y]) +
            (loss : ℝ≥0∞) / 2 ^ (8 * (L : Nat)) ∧
        let Q := qH + qS
        let w := ⌈k / 8⌉ + L + ⌈Spec.Modarith.bits (Q + L) / 8⌉ + 12
        prog.size ≤ 3500 + 2 * ⌈Spec.Modarith.bits (Q + L) / 8⌉ ∧
        (∀ key ∈ support G, ∀ y < key.n,
          let Tf := 6 * (Spec.Modarith.bits key.e + 3) * (w + 1) ^ 2
          ∀ out ∈ support (Machine.run prog (Compile.toMachineAdversary adv.main)
              [.num key.publicKey.n, .num key.publicKey.e, .num y]),
            out.2.calls ≤ 1 ∧
            out.2.cost ≤ 2 ^ 10 * (qProg + 8 * L + 8) * Tf + 2 ^ 12 * w ^ 3 + 2 ^ 6 * out.2.io) ∧

        (k = 2048 → L = 32 → Q < 2 ^ 128 →
          SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (hashSpec L)) adv ≤
            rsaAdvantage G (fun pk y => (·.1.toNat) <$>
              Machine.run prog (Compile.toMachineAdversary adv.main) [.num pk.n, .num pk.e, .num y]) +
              ((Q + 1) ^ 2 : Nat) / 2 ^ 250 ∧

          prog.size ≤ 3510 ∧
          ∀ key ∈ support G, key.e < 2 ^ 17 → ∀ y < key.n,
            ∀ out ∈ support (Machine.run prog (Compile.toMachineAdversary adv.main)
                [.num key.publicKey.n, .num key.publicKey.e, .num y]),
              out.2.calls ≤ 1 ∧
              out.2.cost ≤ 2 ^ 32 * (Q + 2 ^ 9) + 2 ^ 6 * out.2.io) := by
  obtain ⟨verify, hv, hc, red, hr⟩ := security_nat
  refine ⟨verify, hv, fun G L => hc G L L.pos, red, ?_⟩
  intro G L k hk S adv qS qH hQ
  obtain ⟨h1, h2, h3, h4⟩ := hr G L L.pos k hk adv qS qH hQ
  exact ⟨h1, h2, h3, fun h2048 h32 => h4 h2048 (congrArg PNat.val h32)⟩

end RsaPss.Proofs
