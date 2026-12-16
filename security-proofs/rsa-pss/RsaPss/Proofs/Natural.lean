module

import RsaPss.Signer
import all RsaPss.Proofs.Reduction
import Mathlib.Tactic.SplitIfs

namespace RsaPss.Proofs

open Spec.Modarith

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] {L : Nat}
  (F : ∀ {α : Type}, m α → n α)
  (hpure : ∀ {α : Type} (a : α), F (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (g : α → m β), F (x >>= g) = F x >>= fun a => F (g a))
include hpure hbind

theorem map_natural {α β : Type} (f : α → β) (x : m α) : F (f <$> x) = f <$> F x := by
  rw [map_eq_pure_bind, map_eq_pure_bind, hbind]
  simp only [hpure]

theorem mapM_run_natural (hash : List UInt8 → m (Vector UInt8 L)) (seed : List UInt8)
    (l : List Nat) :
    F (List.mapM (fun counter => do
        let C ← OptionT.mk (pure (i2osp counter 4))
        let H ← (OptionT.lift (hash (seed ++ C)) : OptionT m (Vector UInt8 L))
        pure H.toList) l).run =
      (List.mapM (fun counter => do
        let C ← OptionT.mk (pure (i2osp counter 4))
        let H ← (OptionT.lift (F (hash (seed ++ C))) : OptionT n (Vector UInt8 L))
        pure H.toList) l).run := by
  induction l with
  | nil => simp [hpure]
  | cons c l ih =>
    simp only [List.mapM_cons, OptionT.run_bind, OptionT.run_mk, OptionT.run_lift, OptionT.run_pure,
      pure_bind, bind_assoc, Option.elimM]
    rcases i2osp c 4 with _ | C
    · simp [hpure]
    · simp only [Option.elim, hbind, ih]
      congr 1; funext a
      congr 1; funext T
      cases T <;> simp [hpure]

theorem mgf1With_run_natural (hash : List UInt8 → m (Vector UInt8 L)) (seed : List UInt8)
    (len : Nat) :
    F (mgf1With hash seed len).run = (mgf1With (fun x => F (hash x)) seed len).run := by
  unfold mgf1With
  split
  · simp [hpure]
  · simp only [OptionT.run_bind, Option.elimM, hbind, mapM_run_natural F hpure hbind]
    congr 1; funext T
    cases T <;> simp [hpure]

theorem emsaPssEncodeWith_natural (hash : List UInt8 → m (Vector UInt8 L)) (salt M : List UInt8)
    (emBits : Nat) :
    F (emsaPssEncodeWith hash salt M emBits) =
      emsaPssEncodeWith (fun x => F (hash x)) salt M emBits := by
  unfold emsaPssEncodeWith
  simp only [hbind]
  congr 1; funext a
  split
  · simp [hpure]
  · simp only [hbind, mgf1With_run_natural F hpure hbind]
    congr 1; funext b
    congr 1; funext o
    cases o <;> simp [hpure]

theorem pssSignWith_natural (hash : List UInt8 → m (Vector UInt8 L)) (sk : SecretKey)
    (salt M : List UInt8) :
    F (pssSignWith hash sk salt M) = pssSignWith (fun x => F (hash x)) sk salt M := by
  unfold pssSignWith
  simp only [hbind, emsaPssEncodeWith_natural F hpure hbind]
  congr 1; funext o
  cases o <;> simp [hpure]

theorem emsaPssVerifyWith_natural (hash : List UInt8 → m (Vector UInt8 L)) (M EM : List UInt8)
    (emBits sLen : Nat) :
    F (emsaPssVerifyWith hash M EM emBits sLen) =
      emsaPssVerifyWith (fun x => F (hash x)) M EM emBits sLen := by
  unfold emsaPssVerifyWith
  simp only [apply_ite F, hpure, hbind, mgf1With_run_natural F hpure hbind]
  split_ifs <;> try rfl
  all_goals refine bind_congr fun a => ?_
  all_goals refine bind_congr fun o => ?_
  cases o <;> simp [apply_ite F, hpure, map_natural F hpure hbind]

theorem pssVerifyWith_natural (hash : List UInt8 → m (Vector UInt8 L)) (k e : Nat)
    (M S : List UInt8) (sLen : Nat) :
    F (pssVerifyWith hash k e M S sLen) = pssVerifyWith (fun x => F (hash x)) k e M S sLen := by
  unfold pssVerifyWith
  dsimp only
  split_ifs
  · exact hpure _
  · split
    · exact hpure _
    · split
      · exact hpure _
      · exact emsaPssVerifyWith_natural F hpure hbind _ _ _ _ _

end RsaPss.Proofs
