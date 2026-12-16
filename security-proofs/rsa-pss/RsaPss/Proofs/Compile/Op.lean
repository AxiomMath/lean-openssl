module

public import RsaPss.Proofs.Compile.Exec

@[expose] public section

open OracleSpec OracleComp

namespace RsaPss.Proofs.Compile

open Machine Machine.Lib

theorem coupled_det (adv : List Val → M (List Val)) {st : Stmt} {s : State} {sp sp' : PM.State}
    {m : PM.M Unit} (hp : m.run sp = pure ((), sp')) (hw : WP st s fun s' => Sim s sp s' sp') :
    Coupled ((exec adv st).run s) (m.run sp) (fun a b => Sim s sp a.2 b.2) := by
  obtain ⟨s', h1, h2⟩ := hw adv
  rw [h1, hp]
  exact Coupled.pure' h2

abbrev opPost (sp : PM.State) (d : Nat) (o : PM.Op) (args : List Nat) : PM.State :=
  { sp with
    regs := Function.update sp.regs d (o.eval (args.map sp.regs))
    cost := sp.cost + o.priceOf (args.map sp.regs) }

theorem prun_op' (d : Nat) (o : PM.Op) (args : List Nat) (sp : PM.State) :
    (PM.exec (.op d o args)).run sp = pure ((), opPost sp d o args) := prun_op d o args sp

theorem eval_prim {o : PM.Op} {o' : Op} (h : prim o = some o') (args : List PM.Val) :
    toV (o.eval args) = o'.eval (args.map toV) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    cases o <;> simp [prim] at h <;> subst h <;>
    simp [PM.Op.eval, Op.eval, toV_injective.eq_iff]

theorem price_prim {o : PM.Op} {o' : Op} (h : prim o = some o') (ins : List Nat) (out : Nat) :
    o.price ins out = o'.price ins out := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    cases o <;> simp [prim] at h <;> subst h <;> rfl

theorem priceOf_prim {o : PM.Op} {o' : Op} (h : prim o = some o') (args : List PM.Val) :
    o.priceOf args = o'.price (args.map PM.Val.size) (o.eval args).size := by
  rw [← price_prim h]
  cases o <;> simp [prim] at h <;> rfl

theorem map_regs {sp : PM.State} {s : State} (h : SimRel sp s) {args : List Nat}
    (ha : ∀ r ∈ args, r < R) : (args.map (· + 1)).map s.regs = (args.map sp.regs).map toV := by
  simp only [List.map_map]
  exact List.map_congr_left fun r hr => h.regs r (ha r hr)

theorem wp_prim {o : PM.Op} {o' : Op} (ho : prim o = some o') {d : Nat} {args : List Nat}
    (hd : d < R) (ha : ∀ r ∈ args, r < R) {sp : PM.State} {s : State} (h : SimRel sp s) :
    WP (compileOp d o args) s fun s' => Sim s sp s' (opPost sp d o args) := by
  simp only [compileOp, ho]
  refine wp_op ?_
  rw [map_regs h ha, ← eval_prim ho]
  refine sim_write hd h (fun r _ hrd => ?_) (by simp) rfl rfl ?_
  · simp [Function.update_of_ne (show r + 1 ≠ d + 1 by omega)]
  · simp only [State.set_cost, State.paid_cost, List.map_map, Function.comp_def, size_toV,
      priceOf_prim ho]
    exact le_rfl

theorem wp_routine {st : Stmt} {s : State} {sp : PM.State} {d T bnd : Nat} {o : PM.Op}
    {args : List Nat} (hT : tmp ≤ T) (hd : d < R) (h : SimRel sp s)
    (hc : Computes st T [(d + 1, toV (o.eval (args.map sp.regs)))] bnd s)
    (hb : bnd ≤ o.priceOf (args.map sp.regs)) :
    WP st s fun s' => Sim s sp s' (opPost sp d o args) :=
  hc.wp fun _ hp => sim_post hT hd h hp hb

macro "msimp_at" : tactic => `(tactic| simp (disch := omega) only [State.paid_regs, State.set_regs,
  State.paid_tables, State.set_tables, State.paid_io, State.set_io, State.paid_cost,
  State.set_cost, Function.update_self, Function.update_of_ne, List.map, Op.eval, Op.price] at *)

theorem lt_tmp {r : Nat} (h : r < R) : r + 1 < tmp := by simp only [tmp]; omega

theorem wp_gcd {d a b : Nat} (hd : d < R) (ha : a < R) (hb : b < R) {sp : PM.State} {s : State}
    (h : SimRel sp s) :
    WP (compileOp d .gcd [a, b]) s fun s' => Sim s sp s' (opPost sp d .gcd [a, b]) := by
  simp only [compileOp, prim]
  have hc := gcd_spec s (lt_tmp hd) (lt_tmp ha) (lt_tmp hb)
  refine wp_routine le_rfl hd h (by simpa [h.regs a ha, h.regs b hb, PM.Op.eval] using hc) ?_
  simp [PM.Op.priceOf, PM.Op.price, h.regs a ha, h.regs b hb]

theorem wp_bits {d a : Nat} (hd : d < R) (ha : a < R) {sp : PM.State} {s : State}
    (h : SimRel sp s) :
    WP (compileOp d .bits [a]) s fun s' => Sim s sp s' (opPost sp d .bits [a]) := by
  simp only [compileOp, prim]
  have hc := bits_spec s (lt_tmp hd) (lt_tmp ha)
  refine wp_routine le_rfl hd h (by simpa [h.regs a ha, PM.Op.eval] using hc) ?_
  simp [PM.Op.priceOf, PM.Op.price, h.regs a ha]

theorem eval_clearTop (k a : PM.Val) :
    PM.Op.eval .clearTop [k, a] = .bytes (clearBytes k.toNat a.toBytes) := by
  simp only [PM.Op.eval]
  cases a.toBytes <;> rfl

theorem wp_clearTop {d k a : Nat} (hd : d < R) (hk : k < R) (ha : a < R) {sp : PM.State}
    {s : State} (h : SimRel sp s) :
    WP (compileOp d .clearTop [k, a]) s fun s' => Sim s sp s' (opPost sp d .clearTop [k, a]) := by
  simp only [compileOp, prim]
  have hc := clearTop_spec s (lt_tmp hd) (lt_tmp hk) (lt_tmp ha)
  refine wp_routine le_rfl hd h (by simpa [h.regs k hk, h.regs a ha, eval_clearTop] using hc) ?_
  simp [PM.Op.priceOf, PM.Op.price, h.regs k hk, h.regs a ha]

theorem wp_powMod {d a b m : Nat} (hd : d < R) (ha : a < R) (hb : b < R) (hm : m < R)
    {sp : PM.State} {s : State} (h : SimRel sp s) :
    WP (compileOp d .powMod [a, b, m]) s fun s' => Sim s sp s' (opPost sp d .powMod [a, b, m]) := by
  simp only [compileOp, prim, guard, tmp]
  mstep; mstep
  refine wp_seqs_one (wp_ite (fun hc => ?_) (fun hc => ?_))
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hpos : 0 < (sp.regs m).toNat := by by_contra hz; simp [hz] at hc
    refine (powMod_spec_bits _ (by omega) (by omega) (by omega) (by omega)
      (by msimp; rw [h.regs m hm, toNat_toV]; exact hpos)).wp fun s' hp => ?_
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · rw [hp.reg (r + 1) (by omega) (by omega)]; msimp
    · rw [hp.val]; msimp
      rw [h.regs a ha, h.regs b hb, h.regs m hm]
      simp [PM.Op.eval, Nat.powMod_def, hpos.ne']
    · rw [hp.tables]; msimp
    · rw [hp.io]; msimp
    · refine le_trans hp.cost ?_
      msimp
      rw [h.regs a ha, h.regs b hb, h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, toNat_toV] at ho ⊢
      omega
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hz : (sp.regs m).toNat = 0 := by by_contra hz; simp [Nat.pos_of_ne_zero hz] at hc
    mstep
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · msimp
    · msimp; simp [PM.Op.eval, hz]
    · msimp
    · msimp
    · msimp
      rw [h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, toNat_toV] at ho ⊢
      simp only [toNat_num, Nat.add_zero, size_num_zero] at ho ⊢
      have : 1 ≤ powModBitsCost (sp.regs a).size (sp.regs b).size
          (Spec.Modarith.bits (sp.regs b).toNat) (sp.regs m).size := by
        unfold powModBitsCost; omega
      omega

theorem wp_mulPowMod {d c a b m : Nat} (hd : d < R) (hc0 : c < R) (ha : a < R) (hb : b < R) (hm : m < R)
    {sp : PM.State} {s : State} (h : SimRel sp s) :
    WP (compileOp d .mulPowMod [c, a, b, m]) s fun s' => Sim s sp s' (opPost sp d .mulPowMod [c, a, b, m]) := by
  simp only [compileOp, prim, guard, tmp]
  mstep; mstep
  refine wp_seqs_one (wp_ite (fun hc => ?_) (fun hc => ?_))
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hpos : 0 < (sp.regs m).toNat := by by_contra hz; simp [hz] at hc
    refine (MulPow.mulPowMod_spec _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by msimp; rw [h.regs m hm, toNat_toV]; exact hpos)).wp fun s' hp => ?_
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · rw [hp.reg (r + 1) (by omega) (by omega)]; msimp
    · rw [hp.val]; msimp
      rw [h.regs c hc0, h.regs a ha, h.regs b hb, h.regs m hm]
      simp [PM.Op.eval, Nat.powMod_def, hpos.ne', Nat.mul_mod, Nat.pow_mod]
    · rw [hp.tables]; msimp
    · rw [hp.io]; msimp
    · refine le_trans hp.cost ?_
      msimp
      rw [h.regs c hc0, h.regs a ha, h.regs b hb, h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, toNat_toV] at ho ⊢
      omega
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hz : (sp.regs m).toNat = 0 := by by_contra hz; simp [Nat.pos_of_ne_zero hz] at hc
    mstep
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · msimp
    · msimp; simp [PM.Op.eval, hz]
    · msimp
    · msimp
    · msimp
      rw [h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, toNat_toV] at ho ⊢
      simp only [toNat_num, Nat.add_zero, size_num_zero] at ho ⊢
      have : 1 ≤ MulPow.mulPowCost (sp.regs c).size (sp.regs a).size (sp.regs b).size
          (Spec.Modarith.bits (sp.regs b).toNat) (MulPow.popc (sp.regs b).toNat) (sp.regs m).size := by
        unfold MulPow.mulPowCost; omega
      omega

theorem wp_modInv {d a m : Nat} (hd : d < R) (ha : a < R) (hm : m < R)
    {sp : PM.State} {s : State} (h : SimRel sp s) :
    WP (compileOp d .modInv [a, m]) s fun s' => Sim s sp s' (opPost sp d .modInv [a, m]) := by
  simp only [compileOp, prim, guard, tmp]
  mstep; mstep
  refine wp_seqs_one (wp_ite (fun hc => ?_) (fun hc => ?_))
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hpos : 0 < (sp.regs m).toNat := by by_contra hz; simp [hz] at hc
    refine (modInv_spec _ (by omega) (by omega) (by omega)
      (by msimp; rw [h.regs m hm, toNat_toV]; exact hpos)).wp fun s' hp => ?_
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · rw [hp.reg (r + 1) (by omega) (by omega)]; msimp
    · rw [hp.val]; msimp
      rw [h.regs a ha, h.regs m hm]
      simp [PM.Op.eval]
    · rw [hp.tables]; msimp
    · rw [hp.io]; msimp
    · refine le_trans hp.cost ?_
      msimp
      rw [h.regs a ha, h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, PM.Op.price] at ho ⊢
      omega
  · msimp_at
    rw [h.regs m hm, toNat_toV] at hc
    have hz : (sp.regs m).toNat = 0 := by by_contra hz; simp [Nat.pos_of_ne_zero hz] at hc
    mstep
    refine sim_write hd h (fun r hr hrd => ?_) ?_ ?_ ?_ ?_
    · msimp
    · msimp; simp [PM.Op.eval, hz, euclidInv, invLoop]
    · msimp
    · msimp
    · msimp
      rw [h.regs m hm]
      have ho : (Val.num (if (Val.num 0).toNat < (toV (sp.regs m)).toNat then 1 else 0)).size ≤ 1 := by
        split <;> simp
      simp only [linear, List.sum_cons, List.sum_nil, size_num_zero, size_toV, List.map,
        PM.Op.priceOf, PM.Op.price] at ho ⊢
      simp only [toNat_num, Nat.add_zero, size_num_zero] at ho ⊢
      have : 1 ≤ modInvCost (sp.regs a).size (sp.regs m).size := by
        have := Nat.mul_pos (Nat.add_one_pos (sp.regs a).size) (Nat.add_one_pos (sp.regs m).size)
        unfold modInvCost; omega
      omega

end RsaPss.Proofs.Compile
