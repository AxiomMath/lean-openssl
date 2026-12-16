module

public import Gf2Poly.Euclid

@[expose] public section

/-!
# Frobenius, Fermat's little theorem in `GF(2^d)`, and Rabin's irreducibility test

`frob k a` is `a^(2^k)`. Squaring is a ring endomorphism in characteristic `2`, so `frob k` is
one (`frob_xor`, `frob_clmul`). Modulo `g`, the `k` with `a^(2^k) ≡ a` for all `a` are closed
under sums and differences (`Fixed`), and contain `k` as soon as `x^(2^k) ≡ x`
(`Fixed.of_x`). For an irreducible `g` of degree `d`, `F₂[x]/(g)` is a field with `2^d`
elements, so `a^(2^d) ≡ a` (`Irreducible.fixed`, Fermat's little theorem). Rabin's test
follows: if `x^(2^m) ≡ x (mod f)`, for `m = deg f`, and `x^(2^(m/q)) − x` is invertible modulo `f`
for each `q` of a set that covers the proper divisors of `m` (each divides `m/q` for one of them),
then `f` is irreducible (`irreducible_of_rabin`): an irreducible factor `g` of degree `d < m`
would fix `gcd(d, m)`, a proper divisor of `m`.
-/

namespace Spec.Gf2Poly

/-! ## Powers -/

/-- `a²`. -/
def sq (a : Nat) : Nat := clmul a a

/-- `aᵏ`. -/
def pow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => clmul (pow a k) a

/-- `a^(2^k)`: `a` squared `k` times. -/
def frob : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => sq (frob k a)

theorem sq_xor (a b : Nat) : sq (a ^^^ b) = sq a ^^^ sq b := by
  unfold sq
  rw [xor_clmul, clmul_xor, clmul_xor, clmul_comm b a]
  have : ∀ x y z : Nat, x ^^^ y ^^^ (y ^^^ z) = x ^^^ z := by
    intro x y z; rw [Nat.xor_assoc, ← Nat.xor_assoc y, Nat.xor_self, Nat.zero_xor]
  exact this _ _ _

theorem sq_clmul (a b : Nat) : sq (clmul a b) = clmul (sq a) (sq b) := by
  unfold sq
  rw [clmul_assoc, clmul_assoc, clmul_left_comm b a b]

theorem frob_xor (k a b : Nat) : frob k (a ^^^ b) = frob k a ^^^ frob k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frob, ih, sq_xor]

theorem frob_clmul (k a b : Nat) : frob k (clmul a b) = clmul (frob k a) (frob k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frob, ih, sq_clmul]

theorem frob_zero (k : Nat) : frob k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frob, ih, sq, clmul_zero]

theorem frob_sq (k a : Nat) : frob k (sq a) = sq (frob k a) := frob_clmul k a a

theorem frob_add (k l a : Nat) : frob (k + l) a = frob k (frob l a) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, frob, ih, frob, frob_sq]

theorem frob_add' (k l a : Nat) : frob (k + l) a = frob l (frob k a) := by
  rw [Nat.add_comm, frob_add]

theorem pow_add (a m n : Nat) : pow a (m + n) = clmul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [← Nat.add_assoc, pow, ih, pow, clmul_assoc]

theorem frob_eq_pow (k a : Nat) : frob k a = pow a (2 ^ k) := by
  induction k with
  | zero => simp [frob, pow]
  | succ k ih => rw [frob, ih, Nat.pow_succ, Nat.mul_two, pow_add]; rfl

theorem pow_two_pow (n : Nat) : pow 2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ih, two_pow_clmul, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]

theorem frob_pow (k a n : Nat) : frob k (pow a n) = pow (frob k a) n := by
  induction n with
  | zero =>
    show frob k 1 = 1
    induction k with
    | zero => rfl
    | succ k ih => rw [frob, ih]; rfl
  | succ n ih => rw [pow, frob_clmul, ih, pow]

/-! ## Congruences -/

theorem PDvd.pow_succ {g a : Nat} (n : Nat) (h : PDvd g a) : PDvd g (pow a (n + 1)) :=
  h.clmul_left _

theorem PDvd.pow_congr {g x y : Nat} (n : Nat) (h : PDvd g (x ^^^ y)) :
    PDvd g (pow x n ^^^ pow y n) := by
  induction n with
  | zero => show PDvd g (1 ^^^ 1); rw [Nat.xor_self]; exact PDvd.zero g
  | succ n ih =>
    have e : clmul (pow x n) x ^^^ clmul (pow y n) y =
        clmul (pow x n ^^^ pow y n) x ^^^ clmul (pow y n) (x ^^^ y) := by
      rw [xor_clmul, clmul_xor]
      have : ∀ a b c : Nat, a ^^^ c = a ^^^ b ^^^ (b ^^^ c) := by
        intro a b c; rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_self, Nat.zero_xor]
      exact this _ _ _
    show PDvd g (clmul (pow x n) x ^^^ clmul (pow y n) y)
    rw [e]; exact (ih.clmul_right x).xor (h.clmul_left _)

theorem PDvd.clmul_congr₂ {g x y x' y' : Nat} (h : PDvd g (x ^^^ y)) (h' : PDvd g (x' ^^^ y')) :
    PDvd g (clmul x x' ^^^ clmul y y') := by
  have e : clmul x x' ^^^ clmul y y' = clmul (x ^^^ y) x' ^^^ clmul y (x' ^^^ y') := by
    rw [xor_clmul, clmul_xor]
    have : ∀ a b c : Nat, a ^^^ c = a ^^^ b ^^^ (b ^^^ c) := by
      intro a b c; rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_self, Nat.zero_xor]
    exact this _ _ _
  rw [e]; exact (h.clmul_right x').xor (h'.clmul_left y)

theorem PDvd.frob_congr {g x y : Nat} (k : Nat) (h : PDvd g (x ^^^ y)) :
    PDvd g (frob k x ^^^ frob k y) := by
  obtain ⟨q, hq⟩ := h
  rw [← frob_xor, hq, frob_clmul, frob_eq_pow k g]
  have : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
  rw [this]
  exact ((PDvd.refl g).pow_succ _).clmul_left _

theorem PDvd.symm {g x y : Nat} (h : PDvd g (x ^^^ y)) : PDvd g (y ^^^ x) := by
  rwa [Nat.xor_comm]

theorem PDvd.trans' {g x y z : Nat} (h : PDvd g (x ^^^ y)) (h' : PDvd g (y ^^^ z)) :
    PDvd g (x ^^^ z) := by
  have := h.xor h'
  rwa [Nat.xor_assoc, ← Nat.xor_assoc y, Nat.xor_self, Nat.zero_xor] at this

/-! ## The exponents that `frob` fixes modulo `g` -/

/-- `a^(2^k) ≡ a (mod g)` for every `a`. -/
def Fixed (g k : Nat) : Prop := ∀ a, PDvd g (frob k a ^^^ a)

/-- `x^(2^k) ≡ x` gives `a^(2^k) ≡ a` for every `a`, as `frob k` is a ring endomorphism. -/
theorem Fixed.of_x {g k : Nat} (h : PDvd g (frob k 2 ^^^ 2)) : Fixed g k := by
  intro a
  induction a using xor_induction with
  | zero => rw [frob_zero, Nat.xor_self]; exact PDvd.zero g
  | step a n _ ih =>
    rw [frob_xor, ← pow_two_pow, frob_pow,
      show ∀ a b c d : Nat, a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) by
        intro a b c d; ac_rfl]
    exact ih.xor (h.pow_congr n)

theorem Fixed.zero (g : Nat) : Fixed g 0 := fun a => by
  show PDvd g (a ^^^ a); rw [Nat.xor_self]; exact PDvd.zero g

theorem Fixed.add {g k l : Nat} (hk : Fixed g k) (hl : Fixed g l) : Fixed g (k + l) := fun a => by
  rw [frob_add]
  exact ((hl a).frob_congr k).trans' (hk a)

theorem Fixed.sub {g k l : Nat} (hk : Fixed g k) (hkl : Fixed g (k + l)) : Fixed g l := fun a => by
  have h1 := hkl a
  rw [frob_add'] at h1
  exact ((hk a).frob_congr l).symm.trans' h1

theorem Fixed.mul {g k : Nat} (hk : Fixed g k) (n : Nat) : Fixed g (k * n) := by
  induction n with
  | zero => exact Fixed.zero g
  | succ n ih => rw [Nat.mul_succ]; exact ih.add hk

theorem Fixed.of_dvd {g k l : Nat} (hk : Fixed g k) (h : k ∣ l) : Fixed g l := by
  obtain ⟨n, rfl⟩ := h; exact hk.mul n

theorem Fixed.gcd {g k l : Nat} (hk : Fixed g k) (hl : Fixed g l) : Fixed g (Nat.gcd k l) := by
  induction k, l using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hl
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hk
    have hmul := hk.mul (n / m)
    apply hmul.sub
    rw [Nat.div_add_mod]; exact hl

/-! ## Fermat's little theorem in `F₂[x]/(g)` -/

/-- `g` irreducible is prime. -/
theorem Irreducible.dvd_of_dvd_clmul {g a x : Nat} (hg : Irreducible g) (ha : ¬ PDvd g a)
    (h : PDvd g (clmul a x)) : PDvd g x := by
  have hg0 := hg.ne_zero
  have ha0 : polyMod a g ≠ 0 := fun h0 => ha ((polyMod_eq_zero_iff hg0).1 h0)
  have hinv := inv_spec hg ha0 (polyMod_lt hg0 a)
  generalize polyMod (euclid (4 * bits g) (polyMod a g) g 1 0) g = b at hinv
  -- `a b ≡ 1`, so `x ≡ b (a x) ≡ 0`.
  rw [polyMod_clmul_polyMod_left hg0, ← polyMod_one hg.1] at hinv
  have h1 : PDvd g (clmul a b ^^^ 1) := by
    have := (polyMod_dvd hg0 (clmul a b)).xor (dvd_polyMod_xor hg0 1)
    rwa [hinv, Nat.xor_assoc, ← Nat.xor_assoc (polyMod 1 g), Nat.xor_self, Nat.zero_xor] at this
  have h2 := h1.clmul_right x
  rw [xor_clmul, one_clmul, clmul_assoc, clmul_left_comm] at h2
  exact h2.of_xor_left (h.clmul_left b)

/-- The product of a list. -/
def prod (l : List Nat) : Nat := l.foldr clmul 1

theorem prod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : prod l₁ = prod l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [prod, List.foldr_cons] at *; rw [ih]
  | swap x y l => simp only [prod, List.foldr_cons]; rw [clmul_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem prod_map_congr {g : Nat} (φ ψ : Nat → Nat) :
    ∀ l : List Nat, (∀ x ∈ l, PDvd g (φ x ^^^ ψ x)) →
      PDvd g (prod (l.map φ) ^^^ prod (l.map ψ))
  | [], _ => by show PDvd g (1 ^^^ 1); rw [Nat.xor_self]; exact PDvd.zero g
  | x :: l, h => by
    show PDvd g (clmul (φ x) (prod (l.map φ)) ^^^ clmul (ψ x) (prod (l.map ψ)))
    exact (h x List.mem_cons_self).clmul_congr₂
      (prod_map_congr φ ψ l fun y hy => h y (List.mem_cons_of_mem x hy))

theorem prod_map_clmul (a : Nat) :
    ∀ l : List Nat, prod (l.map (clmul a ·)) = clmul (pow a l.length) (prod l)
  | [] => by simp [prod, pow]
  | x :: l => by
    show clmul (clmul a x) (prod (l.map (clmul a ·))) = clmul (pow a (l.length + 1)) (clmul x (prod l))
    rw [prod_map_clmul a l, pow, clmul_comm (pow a l.length) a, clmul_assoc, clmul_assoc,
      clmul_left_comm x]

theorem Irreducible.not_dvd_prod {g : Nat} (hg : Irreducible g) :
    ∀ l : List Nat, (∀ x ∈ l, ¬ PDvd g x) → ¬ PDvd g (prod l)
  | [], _ => fun h => by
    have := h.eq_one; have := hg.1; subst_vars; simp at this
  | x :: l, h => fun h' => by
    simp only [prod, List.foldr_cons] at h'
    exact hg.not_dvd_prod l (fun y hy => h y (List.mem_cons_of_mem x hy))
      (hg.dvd_of_dvd_clmul (h x List.mem_cons_self) h')

theorem nodup_map_of_inj {φ : Nat → Nat} :
    ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, φ x = φ y → x = y) → (l.map φ).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hl, h => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj l hl.2 fun a ha b hb => h a (List.mem_cons_of_mem x ha) b
      (List.mem_cons_of_mem x hb)⟩
    intro hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx
    exact hl.1 (h x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy.symm ▸ hy)

/-- Fermat's little theorem: for `g` irreducible of degree `d`, `a^(2^d) ≡ a (mod g)`. -/
theorem Irreducible.fixed {g : Nat} (hg : Irreducible g) : Fixed g g.log2 := by
  intro a
  have hg0 := hg.ne_zero
  generalize hN : 2 ^ g.log2 = N
  have hN1 : 1 ≤ N := hN ▸ Nat.one_le_two_pow
  rw [frob_eq_pow, hN]
  by_cases ha : PDvd g a
  · rw [show N = (N - 1) + 1 by omega]
    exact (ha.pow_succ _).xor ha
  · -- `a₀ = a mod g` permutes the nonzero residues `L` by multiplication.
    generalize ha₀ : polyMod a g = a₀
    have ha₀0 : a₀ ≠ 0 := fun h0 => ha ((polyMod_eq_zero_iff hg0).1 (ha₀ ▸ h0))
    have ha₀lt : a₀ < N := hN ▸ ha₀ ▸ polyMod_lt hg0 a
    have hna₀ : ¬ PDvd g a₀ := fun h => ha₀0 (h.eq_zero_of_lt (hN ▸ ha₀lt))
    have hinv := inv_spec hg ha₀0 (hN ▸ ha₀lt)
    generalize polyMod (euclid (4 * bits g) a₀ g 1 0) g = b at hinv
    let L := List.range' 1 (N - 1)
    have memL : ∀ x, x ∈ L ↔ x ≠ 0 ∧ x < N := by
      intro x; simp only [L, List.mem_range'_1]; omega
    let φ := fun x => polyMod (clmul a₀ x) g
    have hφ : ∀ x, φ x < N := fun x => hN ▸ polyMod_lt hg0 _
    have hφ0 : ∀ x ∈ L, φ x ≠ 0 := by
      intro x hx h0
      have := hg.dvd_of_dvd_clmul hna₀ ((polyMod_eq_zero_iff hg0).1 h0)
      exact ((memL x).1 hx).1 (this.eq_zero_of_lt (hN ▸ ((memL x).1 hx).2))
    have hperm : (L.map φ).Perm L := by
      rw [List.perm_ext_iff_of_nodup]
      · intro y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact (memL _).2 ⟨hφ0 x hx, hφ x⟩
        · intro hy
          obtain ⟨hy0, hyN⟩ := (memL y).1 hy
          have e : φ (polyMod (clmul b y) g) = y := by
            show polyMod (clmul a₀ (polyMod (clmul b y) g)) g = y
            rw [polyMod_clmul_polyMod_right hg0, ← clmul_assoc, ← polyMod_clmul_polyMod_left hg0,
              hinv, one_clmul, polyMod_of_lt hg0 (hN ▸ hyN)]
          refine List.mem_map.2 ⟨_, (memL _).2 ⟨?_, hN ▸ polyMod_lt hg0 _⟩, e⟩
          intro h0; rw [h0] at e
          exact hy0 (e ▸ by simp [φ, polyMod_of_lt hg0 (Nat.two_pow_pos _)])
      · apply nodup_map_of_inj L List.nodup_range'
        intro x hx y hy hxy
        have h1 : PDvd g (clmul a₀ (x ^^^ y)) := by
          rw [← polyMod_eq_zero_iff hg0, clmul_xor, polyMod_xor hg0]
          exact (show φ x ^^^ φ y = 0 by rw [hxy, Nat.xor_self])
        have h2 := (hg.dvd_of_dvd_clmul hna₀ h1).eq_zero_of_lt
          (Nat.xor_lt_two_pow (hN ▸ ((memL x).1 hx).2) (hN ▸ ((memL y).1 hy).2))
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (Nat.testBit · i) h2
        simp only [Nat.testBit_xor, Nat.zero_testBit] at this
        revert this; cases x.testBit i <;> cases y.testBit i <;> simp
      · exact List.nodup_range'
    -- `∏ L = ∏ (a₀ L) ≡ a₀^(N−1) ∏ L`, and `∏ L ≢ 0`, so `a₀^(N−1) ≡ 1`.
    have h1 : PDvd g (prod (L.map φ) ^^^ prod (L.map (clmul a₀ ·))) :=
      prod_map_congr φ (clmul a₀ ·) L fun x _ => dvd_polyMod_xor hg0 _
    rw [prod_perm hperm, prod_map_clmul, List.length_range'] at h1
    have h2 : PDvd g (clmul (prod L) (pow a₀ (N - 1) ^^^ 1)) := by
      rw [clmul_xor, clmul_one, clmul_comm]; exact h1.symm
    have h3 := hg.dvd_of_dvd_clmul (hg.not_dvd_prod L fun x hx h => ((memL x).1 hx).1
      (h.eq_zero_of_lt (hN ▸ ((memL x).1 hx).2))) h2
    have h4 : PDvd g (pow a₀ N ^^^ a₀) := by
      rw [show N = (N - 1) + 1 by omega, pow]
      have := h3.clmul_right a₀
      rwa [xor_clmul, one_clmul] at this
    have h5 : PDvd g (a ^^^ a₀) := ha₀ ▸ polyMod_dvd hg0 a
    exact (h5.pow_congr N).trans' (h4.trans' h5.symm)

/-! ## Rabin's test -/

theorem eq_one_of_log2_eq_zero {d : Nat} (hd : d ≠ 0) (h : d.log2 = 0) : d = 1 := by
  have := lt_of_log2_lt (show d.log2 < 1 by omega); omega

/-- Every polynomial of degree at least `1` has an irreducible factor. -/
theorem exists_irreducible_dvd : ∀ e, 1 ≤ e.log2 → ∃ g, Irreducible g ∧ PDvd g e := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
    intro he
    by_cases hirr : Irreducible e
    · exact ⟨e, hirr, PDvd.refl e⟩
    · have : ∃ d, PDvd d e ∧ d ≠ 1 ∧ d ≠ e := by
        apply Classical.byContradiction; intro hno
        apply hirr
        refine ⟨he, fun d hd => ?_⟩
        apply Classical.byContradiction; intro hne
        exact hno ⟨d, hd, fun h => hne (.inl h), fun h => hne (.inr h)⟩
      obtain ⟨d, hd, hd1, hde⟩ := this
      have he0 : e ≠ 0 := by intro h; subst h; simp at he
      obtain ⟨hd0, hle⟩ := hd.log2_le he0
      have hdl : 1 ≤ d.log2 := by
        apply Classical.byContradiction; intro h
        exact hd1 (eq_one_of_log2_eq_zero hd0 (by omega))
      have hlt : d.log2 < e.log2 := by
        apply Nat.lt_of_le_of_ne hle; intro heq
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; exact he0 hq
        have := (log2_clmul hq0 hd0).1
        rw [← hq] at this
        have hq1 := eq_one_of_log2_eq_zero hq0 (by omega)
        subst hq1; rw [one_clmul] at hq; exact hde hq.symm
      have hde' : d < e := Nat.lt_of_lt_of_le (lt_of_log2_lt hlt) (Nat.log2_self_le he0)
      obtain ⟨g, hg, hgd⟩ := ih d hde' hdl
      exact ⟨g, hg, hgd.trans hd⟩

/-- Rabin's irreducibility test, for `f` of degree `m ≥ 1`: `x^(2^m) ≡ x (mod f)`, and for each
`q` of `qs`, `x^(2^(m/q)) − x` has an inverse `s` modulo `f`, where every proper divisor of `m`
divides `m/q` for some `q` of `qs` dividing `m` (the primes dividing `m` do). -/
theorem irreducible_of_rabin {f : Nat} (hm : 1 ≤ f.log2) (qs : List Nat)
    (hcov : ∀ e, e ∣ f.log2 → e < f.log2 → ∃ q ∈ qs, q ∣ f.log2 ∧ e ∣ f.log2 / q)
    (hfix : PDvd f (frob f.log2 2 ^^^ 2))
    (hq : ∀ q ∈ qs, ∃ s, PDvd f (clmul s (frob (f.log2 / q) 2 ^^^ 2) ^^^ 1)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hm
  refine ⟨hm, fun d hd => ?_⟩
  apply Classical.byContradiction; intro hne
  have hd1 : d ≠ 1 := fun h => hne (.inl h)
  have hdf : d ≠ f := fun h => hne (.inr h)
  obtain ⟨hd0, hle⟩ := hd.log2_le hf0
  have hdl : 1 ≤ d.log2 := by
    apply Classical.byContradiction; intro h
    exact hd1 (eq_one_of_log2_eq_zero hd0 (by omega))
  have hlt : d.log2 < f.log2 := by
    apply Nat.lt_of_le_of_ne hle; intro heq
    obtain ⟨q, hq⟩ := hd
    have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; exact hf0 hq
    have := (log2_clmul hq0 hd0).1
    rw [← hq] at this
    have hq1 := eq_one_of_log2_eq_zero hq0 (by omega)
    subst hq1; rw [one_clmul] at hq; exact hdf hq.symm
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_dvd d hdl
  have hgf := hgd.trans hd
  have hglt : g.log2 < f.log2 :=
    Nat.lt_of_le_of_lt (hgd.log2_le hd0).2 hlt
  -- `g` fixes `deg g` and `m`, so `gcd(deg g, m)`, a proper divisor of `m`.
  have hfixm : Fixed g f.log2 := Fixed.of_x (hgf.trans hfix)
  have hfixe := hg.fixed.gcd hfixm
  have he : Nat.gcd g.log2 f.log2 < f.log2 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ hg.1) hglt
  obtain ⟨q, hq', hqm, heq⟩ := hcov _ (Nat.gcd_dvd_right _ _) he
  have hfixq := hfixe.of_dvd heq
  obtain ⟨s, hs⟩ := hq q hq'
  have h1 : PDvd g (clmul s (frob (f.log2 / q) 2 ^^^ 2) ^^^ 1) := hgf.trans hs
  have h2 : PDvd g (clmul s (frob (f.log2 / q) 2 ^^^ 2)) := (hfixq 2).clmul_left s
  have := (h2.xor h1)
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  have := this.eq_one
  have := hg.1
  subst_vars; simp at this

end Spec.Gf2Poly
