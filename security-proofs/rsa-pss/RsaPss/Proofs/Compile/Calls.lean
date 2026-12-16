module

public import RsaPss.Proofs.Calls
public import RsaPss.Proofs.Compile.Run

@[expose] public section

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

theorem compileOp_callFree (d : Nat) (o : PM.Op) (args : List Nat) :
    (compileOp d o args).callFree = true := by
  unfold compileOp
  split
  · rfl
  · split <;> simp [guard, Lib.powMod, Lib.modInv, Lib.gcd, Lib.bits, clearTop, seqs_callFree,
      Lib.powModBody, MulPow.mulPowMod, MulPow.mulPowBody, Lib.modInvBody, Lib.gcdBody, Lib.bitsBody,
      Stmt.callFree]

theorem compile_callFree : ∀ st : PM.Stmt, (compile st).callFree = true
  | .seq a b | .ite _ a b => by simp [compile, Stmt.callFree, compile_callFree a, compile_callFree b]
  | .loop _ _ b => by simp [compile, Stmt.callFree, compile_callFree b]
  | .op d o args => compileOp_callFree d o args
  | .sampleBytes _ _ => by simp [compile, Lib.sampleBytes, seqs_callFree, Stmt.callFree]
  | .lookup _ _ _ | .insert _ _ _ => by simp [compile, seqs_callFree, Stmt.callFree]
  | .skip | .const _ _ | .sample _ _ => rfl

theorem calls_compileProg (p : PM.Prog) (adv : Adversary) (inputs : List Val) :
    ∀ out ∈ support (Machine.run (compileProg p) adv inputs), out.2.calls ≤ 1 := by
  intro out hout
  have h1 := (compile_callFree p.setup)
  have h2 := (compile_callFree p.finish)
  have := calls_run (p := compileProg p) (by
      intro st hst
      simp only [compileProg, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · simp [coinH, seqs_callFree, Stmt.callFree]
      · simp [wrap, seqs_callFree, Stmt.callFree, compile_callFree]
      · simp [wrap, seqs_callFree, Stmt.callFree, compile_callFree])
    (by simp [compileProg, mainS, seqs_loopsFree, Stmt.loopsFree,
      (Stmt.callFree_count h1).2, (Stmt.callFree_count h2).2]) adv inputs out hout
  simpa [compileProg, mainS, seqs_callCount, Stmt.callCount, (Stmt.callFree_count h1).1,
    (Stmt.callFree_count h2).1] using this

end RsaPss.Proofs.Compile
