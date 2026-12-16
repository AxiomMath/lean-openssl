module

public import RsaPss.Proofs.Inverter
import all IntegerEncoding
import all CeilDiv

namespace RsaPss.Proofs.Inverter

open PM Spec.Notation

public theorem setup_size (L t : Nat) :
    (setup L t).size =
      (setup 0 0).size + ⌈Spec.Modarith.bits L / 8⌉ + ⌈Spec.Modarith.bits t / 8⌉ := by
  have h0 : ⌈Spec.Modarith.bits 0 / 8⌉ = 0 := rfl
  simp only [setup, block, lit, litBytes, Stmt.size, Val.size, h0]
  ring

public theorem prog_size (L qSign qHash : Nat) :
    (prog L qSign qHash).size =
      659 + ⌈Spec.Modarith.bits L / 8⌉ + ⌈Spec.Modarith.bits (tries L qSign qHash) / 8⌉ := by
  have h : hash.size + sign.size + (setup 0 0).size + finish.size = 659 := by decide
  rw [Prog.size, show (prog L qSign qHash).setup = setup L (tries L qSign qHash) from rfl,
    setup_size]
  simp only [prog]
  omega

end RsaPss.Proofs.Inverter
