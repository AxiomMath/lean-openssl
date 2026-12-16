module

public import Gf2PolyCurves.Small
public import Gf2PolyCurves.Mid
public import Gf2PolyCurves.P359
public import Gf2PolyCurves.P409
public import Gf2PolyCurves.P571

@[expose] public section

/-!
# The reduction polynomials of spec/curves/binary's named curves are irreducible

`binaryReductionPolys` lists the 19 reduction polynomials of the binary curves of SEC 2 (v1.0 and
v2.0), ANSI X9.62 (`c2pnb…`, `c2tnb…`) and WTLS, and each passes Rabin's test (`Gf2PolyCurves/`).
-/

namespace Spec.Gf2Poly.Curves

def binaryReductionPolys : List Nat :=
  [x113, x131, x163, x163p, x176, x191, x193, x208, x233, x239,
   x239t, x272, x283, x304, x359, x368, x409, x431, x571]

theorem all_irreducible : ∀ f ∈ binaryReductionPolys, Irreducible f :=
  List.forall_mem_cons.2 ⟨irreducible_x113,
    List.forall_mem_cons.2 ⟨irreducible_x131,
    List.forall_mem_cons.2 ⟨irreducible_x163,
    List.forall_mem_cons.2 ⟨irreducible_x163p,
    List.forall_mem_cons.2 ⟨irreducible_x176,
    List.forall_mem_cons.2 ⟨irreducible_x191,
    List.forall_mem_cons.2 ⟨irreducible_x193,
    List.forall_mem_cons.2 ⟨irreducible_x208,
    List.forall_mem_cons.2 ⟨irreducible_x233,
    List.forall_mem_cons.2 ⟨irreducible_x239,
    List.forall_mem_cons.2 ⟨irreducible_x239t,
    List.forall_mem_cons.2 ⟨irreducible_x272,
    List.forall_mem_cons.2 ⟨irreducible_x283,
    List.forall_mem_cons.2 ⟨irreducible_x304,
    List.forall_mem_cons.2 ⟨irreducible_x359,
    List.forall_mem_cons.2 ⟨irreducible_x368,
    List.forall_mem_cons.2 ⟨irreducible_x409,
    List.forall_mem_cons.2 ⟨irreducible_x431,
    List.forall_mem_cons.2 ⟨irreducible_x571,
    fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem irreducible_of_mem {f : Nat} (h : f ∈ binaryReductionPolys) : Irreducible f :=
  all_irreducible f h

end Spec.Gf2Poly.Curves
