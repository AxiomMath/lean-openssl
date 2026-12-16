module

public import Machine.Proofs.Lib.Core
public import Machine.Proofs.Lib.Size
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import IntegerEncodingTheorems
import all Endian
import all IntegerEncoding

@[expose] public section

namespace Machine.Lib

open OracleComp

def sampleBytes (dst len tmp : Nat) : Stmt :=
  let z := tmp; let zs := tmp + 1; let one := tmp + 2; let w := tmp + 3; let bnd := tmp + 4
  let x := tmp + 5
  seqs [.const z (.num 0), .op zs .i2osp [z, len], .const one (.bytes [1]),
    .op w .append [one, zs], .op bnd .os2ip [w], .sample x bnd, .op dst .i2osp [x, len]]

def sampleBytesCost (L sl : Nat) : Nat := 20 * (L + sl + 2)

theorem leValue_append_single (l : List UInt8) (b : UInt8) :
    Spec.Endian.leValue (l ++ [b]) = Spec.Endian.leValue l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [Spec.Endian.leValue]
  | cons a l ih =>
    simp only [List.cons_append, Spec.Endian.leValue, ih, List.length_cons, Nat.pow_succ]
    change a.toNat + 256 * (_ + _) = a.toNat + 256 * _ + _
    ring

theorem os2ip_cons (b : UInt8) (X : List UInt8) :
    Spec.Modarith.os2ip (b :: X) = b.toNat * 256 ^ X.length + Spec.Modarith.os2ip X := by
  simp only [Spec.Modarith.os2ip, Spec.Endian.beValue, List.reverse_cons,
    leValue_append_single, List.length_reverse]
  ring

def vecNum (L : Nat) (u : Vector UInt8 L) : Fin (256 ^ L - 1 + 1) :=
  ⟨Spec.Modarith.os2ip u.toList, by
    have := Spec.Endian.beValue_lt u.toList
    have h1 : 0 < 256 ^ L := Nat.pow_pos (by omega)
    simp only [Vector.length_toList] at this
    rw [show UInt8.size = 256 from rfl] at this
    change Spec.Endian.beValue u.toList < _
    omega⟩

theorem i2osp_vecNum (L : Nat) (u : Vector UInt8 L) :
    Spec.Modarith.i2osp (vecNum L u).val L = some u.toList :=
  (Spec.Modarith.i2osp_eq_some_iff _ _ _).2 ⟨by simp, rfl⟩

theorem card_uint8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

theorem card_vector (k : ℕ) : Fintype.card (Vector UInt8 k) = 256 ^ k := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 k), Fintype.card_fun, card_uint8,
    Fintype.card_fin]

theorem vecNum_bijective (L : Nat) : Function.Bijective (vecNum L) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun u v h => ?_, ?_⟩
  · have hu := i2osp_vecNum L u
    have hv := i2osp_vecNum L v
    rw [h, hv] at hu
    exact Vector.toList_inj.1 (Option.some.inj hu).symm
  · rw [card_vector, Fintype.card_fin]
    have : 0 < 256 ^ L := Nat.pow_pos (by omega)
    omega

theorem map_uniform_of_bijective {α β : Type} [SampleableType α] [SampleableType β] {F : α → β}
    (hF : Function.Bijective F) : (F <$> ($ᵗ α : ProbComp α)) =ᵈ ($ᵗ β : ProbComp β) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]
  exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete hF

theorem uniformFin_eqd (n : Nat) : ($[0..n] : ProbComp _) =ᵈ ($ᵗ Fin (n + 1) : ProbComp _) := by
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [ProbComp.evalDist_uniformFin, SampleableType.evalDist_uniformSample]

theorem sampleBytes_tail {adv : List Val → M (List Val)} {s S : State} {dst len tmp L : Nat}
    (hdst : dst < tmp) (hlen : len < tmp) (hL : (s.regs len).toNat = L)
    (hS : ∀ q < tmp, S.regs q = s.regs q) (hbnd : S.regs (tmp + 4) = .num (256 ^ L))
    (htab : S.tables = s.tables) (hio : S.io = s.io)
    (hcost : S.cost + (4 * L + (s.regs len).size + 3) ≤
      s.cost + sampleBytesCost L (s.regs len).size) :
    ∃ f : Vector UInt8 L → State,
      (∀ u, Post tmp [(dst, .bytes u.toList)] (sampleBytesCost L (s.regs len).size) s (f u)) ∧
      EvalDistEq ((exec adv (seqs [.sample (tmp + 5) (tmp + 4),
        .op dst .i2osp [tmp + 5, len]])).run S)
        ((fun u => ((), f u)) <$> ($ᵗ Vector UInt8 L)) := by
  let G : Fin (256 ^ L - 1 + 1) → State := fun i =>
    let S' := (S.paid (linear [(Val.num (256 ^ L)).size] (Val.num i.val).size)).set (tmp + 5)
      (.num i.val)
    let ins := [Val.num i.val, S'.regs len]
    (S'.paid (Op.price .i2osp (ins.map Val.size) (Op.eval .i2osp ins).size)).set dst
      (Op.eval .i2osp ins)
  have hrun : (exec adv (seqs [.sample (tmp + 5) (tmp + 4), .op dst .i2osp [tmp + 5, len]])).run S
      = (fun i => ((), G i)) <$> ($[0..256 ^ L - 1] : ProbComp _) := by
    rw [seqs_cons_cons, seqs_one]
    have hr : ∀ r (S : State), StateT.run (read r) S = (pure (S.regs r, S) : ProbComp _) :=
      fun _ _ => rfl
    have he : ∀ d ins out (price : List Nat → Nat → Nat) (S : State),
        StateT.run (emit d ins out price) S =
          (pure ((), (S.paid (price (ins.map Val.size) out.size)).set d out) : ProbComp _) :=
      fun _ _ _ _ _ => rfl
    simp only [exec, StateT.run_bind, hr, pure_bind, hbnd, toNat_num, liftM, StateT.run_monadLift,
      bind_assoc, he, mapM_read_run, map_eq_bind_pure_comp, monadLift_self]
    congr 1
    funext x
    simp only [G, Function.comp_apply]
    msimp
  have hlenS : S.regs len = s.regs len := hS len hlen
  refine ⟨fun u => G (vecNum L u), fun u => ?_, ?_⟩
  · have hx := (vecNum L u).isLt
    have hxs : (Val.num (vecNum L u).val).size ≤ L :=
      size_le_of_lt (by have : 0 < 256 ^ L := Nat.pow_pos (by omega); omega)
    have hbs : (Val.num (256 ^ L)).size ≤ L + 1 :=
      size_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    simp only [G]
    refine ⟨fun q hq hq' => ?_, by simp [htab], by simp [hio], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'
      msimp
      exact hS q hq
    · msimp
      simp [hlenS, hL, i2osp_vecNum]
    · msimp
      simp only [hlenS, hL, Op.eval, toNat_num, i2osp_vecNum, Option.getD_some, linear,
        List.sum_cons, List.sum_nil, size_bytes, Vector.length_toList]
      omega
  · rw [hrun]
    have h := (uniformFin_eqd (256 ^ L - 1)).trans
      (map_uniform_of_bijective (vecNum_bijective L)).symm
    have := EvalDistEq.map h (fun i => ((), G i))
    rw [Functor.map_map] at this
    exact this

theorem sampleBytes_spec {dst len tmp : Nat} (s : State) (hdst : dst < tmp) (hlen : len < tmp)
    (adv : List Val → M (List Val)) :
    ∃ f : Vector UInt8 (s.regs len).toNat → State,
      (∀ u, Post tmp [(dst, .bytes u.toList)]
        (sampleBytesCost (s.regs len).toNat (s.regs len).size) s (f u)) ∧
      EvalDistEq ((exec adv (sampleBytes dst len tmp)).run s)
        ((fun u => ((), f u)) <$> ($ᵗ Vector UInt8 (s.regs len).toNat)) := by
  generalize hL : (s.regs len).toNat = L
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.1
    (Spec.Modarith.i2osp_isSome_of_lt (x := 0) (k := L) (Nat.pow_pos (by omega)))
  have hZl := Spec.Modarith.length_i2osp hZ
  have hZv := Spec.Modarith.os2ip_i2osp hZ
  unfold sampleBytes
  simp only []
  rw [run_seqs_cons (List.cons_ne_nil _ _) (wp_const (Q := (· = _)) rfl adv)]
  rw [run_seqs_cons (List.cons_ne_nil _ _) (wp_op (Q := (· = _)) rfl adv)]
  rw [run_seqs_cons (List.cons_ne_nil _ _) (wp_const (Q := (· = _)) rfl adv)]
  rw [run_seqs_cons (List.cons_ne_nil _ _) (wp_op (Q := (· = _)) rfl adv)]
  rw [run_seqs_cons (List.cons_ne_nil _ _) (wp_op (Q := (· = _)) rfl adv)]
  refine sampleBytes_tail hdst hlen hL (fun q hq => by msimp) ?_ (by msimp) (by msimp) ?_
  · msimp
    simp only [Op.eval, toNat_num, hL, hZ, Option.getD_some, toBytes_bytes]
    rw [show [(1 : UInt8)] ++ Z = 1 :: Z from rfl, os2ip_cons, hZl, hZv]
    simp
  · msimp
    simp only [Op.eval, toNat_num, hL, hZ, Option.getD_some, toBytes_bytes, linear,
      List.sum_cons, List.sum_nil, size_num_zero, size_bytes, List.length_append, hZl,
      List.length_cons, List.length_nil]
    have hb : (Val.num (Spec.Modarith.os2ip ([1] ++ Z))).size ≤ L + 1 := by
      rw [show [(1 : UInt8)] ++ Z = 1 :: Z from rfl, os2ip_cons, hZl, hZv]
      exact size_le_of_lt (by simp; exact Nat.pow_lt_pow_right (by omega) (by omega))
    unfold sampleBytesCost
    omega

end Machine.Lib
