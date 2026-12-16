module

public import Gf2Poly.Field

@[expose] public section

/-!
# Rabin's test, by evaluation

`rabinCheck f` evaluates Rabin's test on `f` (`irreducible_of_rabinCheck`): it squares `x`
modulo `f` (`frobMod`), takes the primes `q` dividing `m = deg f` by trial division, checks that
they cover the proper divisors of `m`, and inverts each `x^(2^(m/q)) − x` with `euclid`. Every step
is `Nat` arithmetic on bits, so that `decide +kernel` can run it.
-/

namespace Spec.Gf2Poly

/-- `a^(2^k) mod f`, reducing after each squaring. -/
def frobMod (f : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => polyMod (sq (frobMod f k a)) f

theorem frobMod_congr {f : Nat} (hf : f ≠ 0) (k a : Nat) : PDvd f (frobMod f k a ^^^ frob k a) := by
  induction k with
  | zero => show PDvd f (a ^^^ a); rw [Nat.xor_self]; exact PDvd.zero f
  | succ k ih =>
    show PDvd f (polyMod (sq (frobMod f k a)) f ^^^ sq (frob k a))
    exact (dvd_polyMod_xor hf _).trans' (ih.clmul_congr₂ ih)

/-- The primes dividing `m`, by trial division. -/
def primeDivisors (m : Nat) : List Nat :=
  (List.range (m + 1)).filter fun q =>
    2 ≤ q && m % q == 0 && (List.range q).all fun r => r < 2 || q % r != 0

/-- Every proper divisor of `m` divides `m/q` for some `q` of `qs` dividing `m`. -/
def coversDivisors (m : Nat) (qs : List Nat) : Bool :=
  (List.range m).all fun e => m % e != 0 || qs.any fun q => m % q == 0 && (m / q) % e == 0

/-- The inverse of `h` modulo `f` that `euclid` finds, if it is one. -/
def invertible (f h : Nat) : Bool :=
  polyMod (clmul (euclid (4 * bits f) (polyMod h f) f 1 0) h) f == 1

/-- Rabin's irreducibility test on `f`. -/
def rabinCheck (f : Nat) : Bool :=
  let m := f.log2
  let qs := primeDivisors m
  1 ≤ m && frobMod f m 2 == polyMod 2 f && coversDivisors m qs &&
    qs.all fun q => invertible f (frobMod f (m / q) 2 ^^^ 2)

theorem coversDivisors_spec {m : Nat} {qs : List Nat} (h : coversDivisors m qs = true) :
    ∀ e, e ∣ m → e < m → ∃ q ∈ qs, q ∣ m ∧ e ∣ m / q := by
  intro e he hlt
  unfold coversDivisors at h
  rw [List.all_eq_true] at h
  have := h e (List.mem_range.2 hlt)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at this
  rcases this with h1 | ⟨q, hq, h2, h3⟩
  · exact absurd (Nat.mod_eq_zero_of_dvd he) h1
  · exact ⟨q, hq, Nat.dvd_of_mod_eq_zero h2, Nat.dvd_of_mod_eq_zero h3⟩

theorem invertible_spec {f h : Nat} (hf : f ≠ 0) (hi : invertible f h = true) :
    ∃ s, PDvd f (clmul s h ^^^ 1) := by
  unfold invertible at hi
  refine ⟨euclid (4 * bits f) (polyMod h f) f 1 0, ?_⟩
  have := polyMod_dvd hf (clmul (euclid (4 * bits f) (polyMod h f) f 1 0) h)
  rwa [beq_iff_eq.1 hi] at this

theorem irreducible_of_rabinCheck {f : Nat} (h : rabinCheck f = true) : Irreducible f := by
  unfold rabinCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hm, hfix⟩, hcov⟩, hq⟩ := h
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hm
  refine irreducible_of_rabin hm _ (coversDivisors_spec hcov) ?_ fun q hq' =>
    invertible_spec hf0 (hq q hq') |>.imp fun s hs => ?_
  · have := (frobMod_congr hf0 f.log2 2).symm.trans' (by rw [hfix]; exact dvd_polyMod_xor hf0 2)
    exact this
  · have hB : PDvd f ((frob (f.log2 / q) 2 ^^^ 2) ^^^ (frobMod f (f.log2 / q) 2 ^^^ 2)) := by
      rw [xor_xor_cancel]; exact (frobMod_congr hf0 _ 2).symm
    have hs' : PDvd f (s ^^^ s) := by rw [Nat.xor_self]; exact PDvd.zero f
    exact (hs'.clmul_congr₂ hB).trans' hs

/-! ## Rabin's test in pieces

The kernel keeps what it evaluates for one declaration until its end, so that `x^(2^m) mod f`
for a large `m` takes memory in proportion to `m`. `frobMod_add` cuts the squarings into pieces,
each its own declaration, and `rabinCheck_of_frob` takes their result. -/

theorem frobMod_add (f j k a : Nat) : frobMod f (j + k) a = frobMod f j (frobMod f k a) := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.add_right_comm]; show polyMod (sq _) f = polyMod (sq _) f; rw [ih]

/-- `rabinCheck f` with `r` for `x^(2^m) mod f`. -/
def rabinCheckWith (f r : Nat) : Bool :=
  let m := f.log2
  let qs := primeDivisors m
  1 ≤ m && r == polyMod 2 f && coversDivisors m qs &&
    qs.all fun q => invertible f (frobMod f (m / q) 2 ^^^ 2)

theorem rabinCheck_of_frob {f r : Nat} (hr : frobMod f f.log2 2 = r)
    (h : rabinCheckWith f r = true) : rabinCheck f = true := by
  subst hr; exact h

end Spec.Gf2Poly
