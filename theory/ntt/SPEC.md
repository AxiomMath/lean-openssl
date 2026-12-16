# SPEC: the number-theoretic transform of ML-KEM

Authority: **FIPS 203** §4.3 (Algorithms 9–12) and §2.3 (`BitRev₇`), read as
mathematics: the ring `R_q = Z_q[X]/(X^256 + 1)` with `q = 3329`, and the NTT
over the roots of `ζ = 17`.

This package is generic mathematics, from scratch (no Mathlib). It never
imports a spec; `spec/key-exchange/mlkem` proves with it that FIPS 203's NTT⁻¹ and NTT
are inverse (`MlKemNttTheorems`).

`Ntt` (namespace `Spec.Ntt`), over any `Lean.Grind.CommRing`:

* The transform as FIPS 203 writes it: the butterflies `nttBlock`
  (`(a, b) ↦ (a + ζb, a − ζb)`) and `invNttBlock` (`(a, b) ↦ (a + b, ζ'(a − b))`:
  Algorithm 10's `(a + b, ζ(b − a))` with `ζ' = −ζ`), `layer` and `layers` (each layer takes the next roots, as
  the algorithms' counter does), `ntt`, `invNtt`; MultiplyNTTs as `baseMul`
  (pair `t` multiplied in `R[Y]/(Y² − γₜ)`, `pmul`); and multiplication in
  `R[X]/(X^N + 1)` as schoolbook `nmul` (`f · g = Σ fᵢ · Xⁱ · g`, with `mulX`
  the shift by `X` that brings the top coefficient back negated).
* **Linearity** (`ntt_add`, `ntt_smul`, `invNtt_add`, `invNtt_smul`).
* **The inverse layers undo the forward layers** (`layers_cancel`): up to
  `2^k` for `k` layers, when each inverse layer's roots are inverse to its
  forward layer's (`CancelRoots`).
* **MultiplyNTTs is a commutative ring multiplication** on vectors
  (`baseMul_comm`, `baseMul_assoc`, `baseMul_vadd_left`, `baseMul_vadd_right`),
  with the vector sums it is used with (`vadd_comm`, `vadd_assoc`, `vsum`).
* **The NTT is evaluation** (`evalAt_layer`): a butterfly's half evaluates in
  `R[Y]/(Y² − γ)` as the whole block did, when `Y^len = ±ζ` there; and
  evaluation turns `nmul` into `pmul` when `Y^N = −1` (`evalAt_nmul`).

`NttMlKem` (namespace `Spec.Ntt.MlKem`), over `primefield/`'s `GF 3329`,
with `zetas = [ζ^BitRev₇(i)]`, `gammas = [ζ^(2·BitRev₇(i)+1)]`, the inverse
roots `izetas = [−ζ^BitRev₇(i)]` for Algorithm 10's `i = 127, …, 1`, and
`ninv = 128⁻¹ = 3303`, **for every polynomial**:

* `invNtt_ntt`: `invNtt izetas ninv (ntt zetas f) = f`, and `ntt_invNtt`: the
  NTT inverts NTT⁻¹ as well;
* `ntt_nmul`: `ntt zetas (nmul f g) = baseMul gammas (ntt zetas f) (ntt zetas g)`,
  the property ML-KEM's `t̂ = Â ∘ ŝ + ê` and `u = NTT⁻¹(Âᵀ ∘ ŷ)` rest on;
* `ntt_pair`: pair `t` of `ntt zetas f` is `f` evaluated in
  `GF(3329)[Y]/(Y² − γₜ)`.

The kernel checks only finitely many facts about the roots, on natural
numbers or in `GF 3329`: `rootsOk` (at each layer, `γₜ^k` is `±` the root of
leaf `t`'s block), `gammaPow128` (`γₜ^128 = −1`), `cancelOk` (the inverse roots
are inverse) and `ninv · 2^7 = 1`. The library builds in about a second.

`NttKpke` (namespace `Spec.Ntt.MlKem`): K-PKE decryption as algebra over
`GF 3329`, for arbitrary vectors (`kpke_decrypt_eq`): if `t̂ = ê + Â ∘ ŝ`,
`u = NTT⁻¹(Âᵀ ∘ ŷ) + e₁` and `v = NTT⁻¹(t̂ᵀ ∘ ŷ) + e₂ + μ`, and decryption sees
`u + Δu` and `v + Δv`, then
`(v + Δv) − NTT⁻¹(ŝᵀ ∘ NTT(u + Δu)) = μ + e₂ + Δv + NTT⁻¹(êᵀ ∘ ŷ) − NTT⁻¹(ŝᵀ ∘ NTT(e₁ + Δu))`.
The key terms cancel by the transpose identity, proved with `ntt_invNtt`,
the linearity of the transforms and the ring algebra of MultiplyNTTs.
