# Machine

[Machine.lean](Machine.lean) defines the machine on which the [RSA-PSS reduction](../rsa-pss) runs. Its header says what to check. `Machine/Proofs` holds software for
the machine and lemmas about it, which the theorems do not trust.
