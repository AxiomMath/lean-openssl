module

public import RsaPss.Proofs.Compile.Run
public import RsaPss.Proofs.Inverter
import all IntegerEncoding
import all CeilDiv

@[expose] public section

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib Spec.Notation

def cs : PM.Stmt → Nat
  | .seq a b => cs a + cs b
  | .ite _ a b => cs a + cs b
  | .loop _ _ body => cs body
  | .const _ v => v.size
  | _ => 0

def eraseC : PM.Stmt → PM.Stmt
  | .seq a b => .seq (eraseC a) (eraseC b)
  | .ite c a b => .ite c (eraseC a) (eraseC b)
  | .loop f c body => .loop f c (eraseC body)
  | .const d _ => .const d (.num 0)
  | st => st

theorem size_compile : ∀ st : PM.Stmt, (compile st).size = (compile (eraseC st)).size + cs st
  | .seq a b => by
    simp only [compile, eraseC, cs, Stmt.size, size_compile a, size_compile b]; omega
  | .ite c a b => by
    simp only [compile, eraseC, cs, Stmt.size, size_compile a, size_compile b]; omega
  | .loop f c body => by
    simp only [compile, eraseC, cs, Stmt.size, size_compile body]; omega
  | .const d v => by
    simp only [compile, eraseC, cs, Stmt.size, toV_num, size_toV]
    simp
  | .skip | .op _ _ _ | .sample _ _ | .sampleBytes _ _ | .lookup _ _ _ | .insert _ _ _ => by
    simp [eraseC, cs]

theorem size_seqs : ∀ (l : List Stmt), l ≠ [] → (seqs l).size = (l.map Stmt.size).sum
  | [a], _ => by rw [seqs_one]; simp
  | a :: b :: rest, _ => by
    rw [seqs_cons_cons]
    simp only [Stmt.size, List.map_cons, List.sum_cons]
    rw [size_seqs (b :: rest) (List.cons_ne_nil _ _)]
    simp

theorem size_compileProg (p : PM.Prog) :
    (compileProg p).size = (compileProg { p with setup := eraseC p.setup }).size + cs p.setup := by
  simp only [Prog.size, compileProg, mainS, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rw [size_seqs _ (List.cons_ne_nil _ _), size_seqs _ (List.cons_ne_nil _ _)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_compile p.setup]
  omega

theorem cs_setup (L t : Nat) :
    cs (Inverter.setup L t) =
      cs (Inverter.setup 0 0) + ⌈Spec.Modarith.bits L / 8⌉ + ⌈Spec.Modarith.bits t / 8⌉ := by
  have h0 : ⌈Spec.Modarith.bits 0 / 8⌉ = 0 := rfl
  simp only [Inverter.setup, Inverter.block, Inverter.lit, Inverter.litBytes, cs, PM.Val.size, h0]
  ring

theorem eraseC_setup (L t : Nat) : eraseC (Inverter.setup L t) = eraseC (Inverter.setup 0 0) := rfl

theorem size_prog (L qS qH : Nat) :
    (compileProg (Inverter.prog L qS qH)).size = 3490 + ⌈Spec.Modarith.bits L / 8⌉ +
      ⌈Spec.Modarith.bits (Inverter.tries L qS qH) / 8⌉ := by
  rw [size_compileProg]
  have e1 : ({ Inverter.prog L qS qH with setup := eraseC (Inverter.prog L qS qH).setup } :
      PM.Prog) = { Inverter.prog 0 0 0 with setup := eraseC (Inverter.setup 0 0) } := by
    simp only [Inverter.prog, eraseC_setup]
  have e2 : (compileProg { Inverter.prog 0 0 0 with setup := eraseC (Inverter.setup 0 0) }).size =
      3460 := by decide +kernel
  have e3 : cs (Inverter.setup 0 0) = 30 := by decide +kernel
  rw [e1, e2, show (Inverter.prog L qS qH).setup = Inverter.setup L (Inverter.tries L qS qH) from rfl,
    cs_setup, e3]
  omega

end RsaPss.Proofs.Compile
