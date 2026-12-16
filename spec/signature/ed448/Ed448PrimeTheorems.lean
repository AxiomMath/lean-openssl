module

public import PrimeField

/-!
# Ed448: `p = 2^448 - 2^224 - 1` is prime

A Pocklington certificate, which `Ed448.lean` needs for the division of `ZMod p`.
-/

namespace Spec.Ed448

open Spec.PrimeField

/-- `2^448 - 2^224 - 1` (RFC 7748 §4.2) is prime. -/
public theorem p448_prime : IsPrime (2 ^ 448 - 2 ^ 224 - 1) := by
  have h61 := IsPrime.of_trial 61 (by decide)
  have h271 := IsPrime.of_trial 271 (by decide)
  have h6197 := IsPrime.of_trial 6197 (by decide +kernel)
  have h116989 := IsPrime.of_trial 116989 (by decide +kernel)
  have h217003 := IsPrime.of_trial 217003 (by decide +kernel)
  have h379979 := IsPrime.of_trial 379979 (by decide +kernel)
  have h1335912079 := IsPrime.of_pocklington_powMod 1335912079 [(6197, 2), (61, 2)]
    (by simp [h6197, h61]) (by decide +kernel)
  have h32061889897 := IsPrime.of_pocklington_powMod 32061889897 [(1335912079, 2)]
    (by simp [h1335912079]) (by decide +kernel)
  have h25136521679249 := IsPrime.of_pocklington_powMod 25136521679249 [(32061889897, 2)]
    (by simp [h32061889897]) (by decide +kernel)
  have h1255525949 := IsPrime.of_pocklington_powMod 1255525949 [(116989, 2)]
    (by simp [h116989]) (by decide +kernel)
  have h1764234391 := IsPrime.of_pocklington_powMod 1764234391 [(217003, 2)]
    (by simp [h217003]) (by decide +kernel)
  have h34741861125639557 := IsPrime.of_pocklington_powMod 34741861125639557 [(1764234391, 2)]
    (by simp [h1764234391]) (by decide +kernel)
  have h36131535570665139281 :=
    IsPrime.of_pocklington_powMod 36131535570665139281 [(34741861125639557, 2)]
      (by simp [h34741861125639557]) (by decide +kernel)
  have h97859369123353 := IsPrime.of_pocklington_powMod 97859369123353 [(379979, 2), (271, 2)]
    (by simp [h379979, h271]) (by decide +kernel)
  have hq1 := IsPrime.of_pocklington_powMod 37414057161322375957408148834323969
    [(25136521679249, 3), (1255525949, 3)] (by simp [h25136521679249, h1255525949])
    (by decide +kernel)
  have hq2 := IsPrime.of_pocklington_powMod 596242599987116128415063 [(36131535570665139281, 3)]
    (by simp [h36131535570665139281]) (by decide +kernel)
  have hq3 := IsPrime.of_pocklington_powMod 167773885276849215533569 [(97859369123353, 3)]
    (by simp [h97859369123353]) (by decide +kernel)
  exact IsPrime.of_pocklington_powMod _
    [(37414057161322375957408148834323969, 2), (596242599987116128415063, 2),
      (167773885276849215533569, 2)]
    (by simp [hq1, hq2, hq3]) (by decide +kernel)

end Spec.Ed448
