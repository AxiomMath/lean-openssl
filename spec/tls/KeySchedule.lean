module

public import Hkdf
public import tls.Wire
import all Init.Data.String.Defs
import all HashFunction
import all Hkdf
import all tls.Wire.Presentation

/-!
# The TLS 1.3 cipher suites and key schedule

Sources: [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846)
- `Aead`, `aes128GcmSha256` … `aes128Ccm8Sha256`, `cipherSuiteOf?`:
  [Appendix B.4](https://www.rfc-editor.org/rfc/rfc9846#appendix-B.4)
- `Suite`: [§7.1](https://www.rfc-editor.org/rfc/rfc9846#section-7.1) (the hash) and
  [§7.3](https://www.rfc-editor.org/rfc/rfc9846#section-7.3) (`key_length`, `iv_length`).
  `iv_length` is the larger of 8 and `N_MIN`
  ([§5.3](https://www.rfc-editor.org/rfc/rfc9846#section-5.3)). `K_LEN` and `N_MIN`:
  [RFC 5116 §5.1–§5.3](https://www.rfc-editor.org/rfc/rfc5116#section-5.1),
  [RFC 6655 §6.1](https://www.rfc-editor.org/rfc/rfc6655#section-6.1) (AES-128-CCM-8),
  [RFC 8439 §2.8](https://www.rfc-editor.org/rfc/rfc8439#section-2.8). The bounds: a hash fits
  `opaque context<0..255>`, and HKDF-Expand gives at most `255*HashLen` octets
  ([RFC 5869 §2.3](https://www.rfc-editor.org/rfc/rfc5869#section-2.3)).
- `tls13Prefix`, `HkdfLabel`, `ValidLabel`, `expandLabel`, `deriveSecret`, `labelDerived` … `labelFinished`,
  `zeroString`, `earlySecret` … `serverApplicationTrafficSecret`: §7.1
- `transcriptHash`, `messageHash`, `transcriptPrefix`:
  [§4.1](https://www.rfc-editor.org/rfc/rfc9846#section-4.1)
- `trafficUpdate`: [§7.2](https://www.rfc-editor.org/rfc/rfc9846#section-7.2)
- `writeKey`, `writeIv`: §7.3
- `finishedKey`, `verifyData`: [§4.5.3](https://www.rfc-editor.org/rfc/rfc9846#section-4.5.3)
-/

namespace Spec.Tls13

open Spec.Notation
open Spec.Tlsext
open Presentation
open Spec.Hmac (hmac)
open Spec.Hkdf (HashLen extract expand)

/-! ## Cipher suites -/

public inductive Aead where
  | aes128Gcm
  | aes256Gcm
  | chacha20Poly1305
  | aes128Ccm
  | aes128Ccm8
  deriving @[expose] DecidableEq, Repr

/-- The AEAD, the hash and the two lengths of a cipher suite. -/
public structure Suite where
  aead : Aead
  hash : HashFunction
  keyLen : Nat
  ivLen : Nat
  hashLen_lt : HashLen hash < UInt8.size
  keyLen_le : keyLen ≤ 255 * HashLen hash
  ivLen_le : ivLen ≤ 255 * HashLen hash

/-- `Hash.length`. -/
abbrev Suite.hashLen (s : Suite) : Nat := HashLen s.hash

/-- TLS_AES_128_GCM_SHA256: AEAD_AES_128_GCM. -/
public abbrev aes128GcmSha256 : Suite :=
  ⟨.aes128Gcm, Spec.Sha2.hashFunction .sha256, 16, max 8 12, by decide, by decide, by decide⟩

/-- TLS_AES_256_GCM_SHA384: AEAD_AES_256_GCM. -/
public abbrev aes256GcmSha384 : Suite :=
  ⟨.aes256Gcm, Spec.Sha2.hashFunction .sha384, 32, max 8 12, by decide, by decide, by decide⟩

/-- TLS_CHACHA20_POLY1305_SHA256: AEAD_CHACHA20_POLY1305. -/
abbrev chacha20Poly1305Sha256 : Suite :=
  ⟨.chacha20Poly1305, Spec.Sha2.hashFunction .sha256, 32, max 8 12, by decide, by decide,
    by decide⟩

/-- TLS_AES_128_CCM_SHA256: AEAD_AES_128_CCM. -/
abbrev aes128CcmSha256 : Suite :=
  ⟨.aes128Ccm, Spec.Sha2.hashFunction .sha256, 16, max 8 12, by decide, by decide, by decide⟩

/-- TLS_AES_128_CCM_8_SHA256: AEAD_AES_128_CCM_8. -/
abbrev aes128Ccm8Sha256 : Suite :=
  ⟨.aes128Ccm8, Spec.Sha2.hashFunction .sha256, 16, max 8 12, by decide, by decide, by decide⟩

/-- The two octets of an Appendix B.4 code point, also usable as a list pattern. -/
@[match_pattern] def suiteBytes (code : CipherSuite) := code.toList

public def cipherSuiteOf? (c : CipherSuite) : Option Suite :=
  open CipherSuite in
  match c.toList with
  | suiteBytes TLS_AES_128_GCM_SHA256 => some aes128GcmSha256
  | suiteBytes TLS_AES_256_GCM_SHA384 => some aes256GcmSha384
  | suiteBytes TLS_CHACHA20_POLY1305_SHA256 => some chacha20Poly1305Sha256
  | suiteBytes TLS_AES_128_CCM_SHA256 => some aes128CcmSha256
  | suiteBytes TLS_AES_128_CCM_8_SHA256 => some aes128Ccm8Sha256
  | _ => none

/-! ## HKDF-Expand-Label and Derive-Secret -/

public def tls13Prefix : List UInt8 := "tls13 ".toUTF8.toList

structure HkdfLabel where
  length : UInt16
  label : opaque<7..255>
  context : opaque<0..255>

instance : Codec HkdfLabel :=
  Codec.ofFields (fun l => (l.length, l.label, l.context)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)

/-- `"tls13 " + Label` fits `opaque label<7..255>`. -/
public abbrev ValidLabel (label : List UInt8) : Prop :=
  7 ≤ (tls13Prefix ‖ label).length ∧ (tls13Prefix ‖ label).length ≤ 255

def expandLabel (s : Suite) (secret : s.hash.Digest) (label context : List UInt8) (length : Nat)
    (hl : ValidLabel label) (hc : context.length ≤ 255) (hL : length ≤ 255 * s.hashLen) :
    Vector UInt8 length :=
  have hlength : length < UInt16.size := by
    have h := s.hashLen_lt
    simp only [Suite.hashLen] at hL
    simp only [UInt8.size] at h
    simp only [UInt16.size]
    omega
  let hkdfLabel : HkdfLabel :=
    ⟨UInt16.ofNatLT length hlength, opaqueOf (tls13Prefix ‖ label) hl,
      opaqueOf context ⟨Nat.zero_le _, hc⟩⟩
  expand s.hash secret (encode hkdfLabel) length hL

public def transcriptHash (s : Suite) (messages : List UInt8) : List UInt8 :=
  (s.hash.hash messages).toList

def deriveSecret (s : Suite) (secret : s.hash.Digest) (label messages : List UInt8)
    (hl : ValidLabel label) : s.hash.Digest :=
  expandLabel s secret label (transcriptHash s messages) s.hashLen hl
    (by rw [transcriptHash, Vector.length_toList]; exact Nat.le_of_lt_succ s.hashLen_lt)
    (Nat.le_mul_of_pos_left _ (by decide))

public def labelDerived : List UInt8 := "derived".toUTF8.toList
public def labelCHsTraffic : List UInt8 := "c hs traffic".toUTF8.toList
public def labelSHsTraffic : List UInt8 := "s hs traffic".toUTF8.toList
public def labelCApTraffic : List UInt8 := "c ap traffic".toUTF8.toList
public def labelSApTraffic : List UInt8 := "s ap traffic".toUTF8.toList
def labelTrafficUpd : List UInt8 := "traffic upd".toUTF8.toList
def labelKey : List UInt8 := "key".toUTF8.toList
def labelIv : List UInt8 := "iv".toUTF8.toList
def labelFinished : List UInt8 := "finished".toUTF8.toList

/-! ## The secrets -/

/-- The "0" of the diagram, and the value of a secret that is not available. -/
public def zeroString (s : Suite) : List UInt8 := List.replicate s.hashLen 0

public def earlySecret (s : Suite) (psk : List UInt8) : s.hash.Digest :=
  extract s.hash (zeroString s) psk

public def handshakeSecret (s : Suite) (early : s.hash.Digest) (sharedSecret : List UInt8) :
    s.hash.Digest :=
  extract s.hash (deriveSecret s early labelDerived [] (by decide +kernel)).toList sharedSecret

public def clientHandshakeTrafficSecret (s : Suite) (handshake : s.hash.Digest) (messages : List UInt8) :
    s.hash.Digest :=
  deriveSecret s handshake labelCHsTraffic messages (by decide +kernel)

public def serverHandshakeTrafficSecret (s : Suite) (handshake : s.hash.Digest) (messages : List UInt8) :
    s.hash.Digest :=
  deriveSecret s handshake labelSHsTraffic messages (by decide +kernel)

public def mainSecret (s : Suite) (handshake : s.hash.Digest) : s.hash.Digest :=
  extract s.hash (deriveSecret s handshake labelDerived [] (by decide +kernel)).toList (zeroString s)

public def clientApplicationTrafficSecret (s : Suite) (main : s.hash.Digest) (messages : List UInt8) :
    s.hash.Digest :=
  deriveSecret s main labelCApTraffic messages (by decide +kernel)

public def serverApplicationTrafficSecret (s : Suite) (main : s.hash.Digest) (messages : List UInt8) :
    s.hash.Digest :=
  deriveSecret s main labelSApTraffic messages (by decide +kernel)

/-- `application_traffic_secret_N+1` from `application_traffic_secret_N`. -/
public def trafficUpdate (s : Suite) (secret : s.hash.Digest) : s.hash.Digest :=
  expandLabel s secret labelTrafficUpd [] s.hashLen (by decide +kernel) (by decide)
    (Nat.le_mul_of_pos_left _ (by decide))

public def writeKey (s : Suite) (secret : s.hash.Digest) : Vector UInt8 s.keyLen :=
  expandLabel s secret labelKey [] s.keyLen (by decide +kernel) (by decide) s.keyLen_le

public def writeIv (s : Suite) (secret : s.hash.Digest) : Vector UInt8 s.ivLen :=
  expandLabel s secret labelIv [] s.ivLen (by decide +kernel) (by decide) s.ivLen_le

def finishedKey (s : Suite) (baseKey : s.hash.Digest) : s.hash.Digest :=
  expandLabel s baseKey labelFinished [] s.hashLen (by decide +kernel) (by decide)
    (Nat.le_mul_of_pos_left _ (by decide))

public def verifyData (s : Suite) (baseKey : s.hash.Digest) (messages : List UInt8) : s.hash.Digest :=
  hmac s.hash (finishedKey s baseKey).toList (transcriptHash s messages)

/-! ## The transcript -/

/-- The message that replaces ClientHello1 in the transcript after a HelloRetryRequest. -/
def messageHash (s : Suite) (clientHello1 : List UInt8) : List UInt8 :=
  encode (⟨HandshakeType.message_hash, opaqueOf (transcriptHash s clientHello1)
    ⟨Nat.zero_le _, by
      rw [transcriptHash, Vector.length_toList]
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le s.hashLen_lt (by decide))⟩⟩ : Handshake)

/-- The ClientHellos and the HelloRetryRequest, as the transcript has them. -/
public def transcriptPrefix (s : Suite) : List (List UInt8) → List UInt8
  | [clientHello] => clientHello
  | clientHello1 :: rest => messageHash s clientHello1 ‖ rest.flatten
  | [] => []

end Spec.Tls13
