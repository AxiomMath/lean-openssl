module

/-!
# Zero padding

Sources: the padding with zero bytes to a whole number of blocks in
- [NIST SP 800-38C](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf) Appendices
  [A.2.2](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=19) and
  [A.2.3](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38c.pdf#page=20)
- [NIST SP 800-38D](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf)
  [§7.1](https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf#page=22), steps 2 and 4
  (`0ˢ`, `0ᵛ`, `0ᵘ`)
- [NIST SP 800-38F](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-38F.pdf)
  [§6.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-38F.pdf#page=23), Algorithm 5, steps 2 and 3
  (`PAD`)
- [NIST SP 800-90A Rev. 1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf)
  [§10.3.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-90Ar1.pdf#page=68), step 5
- [RFC 8439 §2.8](https://www.rfc-editor.org/rfc/rfc8439#section-2.8) (`pad16`)

and with zero bits in
- [RFC 4648 §4](https://www.rfc-editor.org/rfc/rfc4648#section-4), to whole 6-bit groups
- [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf)
  [Appendix B.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=34), Algorithm 11,
  to whole bytes
-/

namespace Spec

/-- The fewest copies of `zero`, possibly none, that make `x` a whole number of `k`-element
blocks. -/
public def zeroPad {α : Type} (k : Nat) (zero : α) (x : List α) : List α :=
  List.replicate ((k - x.length % k) % k) zero

end Spec
