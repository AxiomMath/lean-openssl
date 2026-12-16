import Audit
import Spec
import HostComp
import Partial
import Implementation
import Aes
import AesFieldTheorems
import AesTheorems
import AesModesCcm
import AesModesCcmTheorems
import AesModesGcm
import AesModesGcmTheorems
import Asn1
import Asn1Theorems
import Ber
import BerTheorems
import Asn1Time
import Asn1TimeTheorems
import Block
import BlockTheorems
import Butterfly
import Byte
import ByteTheorems
import CeilDiv
import CeilDivTheorems
import Endian
import EndianTheorems
import HashFunction
import Notation
import NotationTheorems
import Padding
import PaddingTheorems
import ZMod
import ZModTheorems
import Algorithms.Hashes
import Algorithms.Signatures
import Algorithms.Keys
import AlgorithmsTheorems
import Calendar
import CalendarTheorems
import OpenSslOidTable
import OpenSslOidRegistry
import OpenSslOidRegistryTheorems
import Extensions
import PathBuilding
import CertChain
import CertChainTheorems
import CertMatch
import CertMatchTheorems
import Chacha
import ChachaTheorems
import Curve25519
import Curve25519EdwardsTheorems
import Curve25519Theorems
import Drbg
import DrbgTheorems
import Dsa
import DsaTheorems
import BinaryCurves
import BinaryEcdsa
import BinaryEcdsaTheorems
import EcBinary
import EcBinaryTheorems
import PrimeCurves
import EcCurve
import EcCurveTheorems
import Ecdsa
import EcdsaDraws
import EcdsaTheorems
import Ed25519
import Ed25519Theorems
import Ed448
import Ed448PrimeTheorems
import Ed448Theorems
import EcParameters
import PssParameters
import PublicKey
import Signature
import PublicKeyTheorems
import Hkdf
import HkdfTheorems
import Hmac
import HmacTheorems
import Md5
import Md5Theorems
import MlDsa
import MlDsaTheorems
import MlKem
import MlKemAuxiliary
import MlKemAuxiliaryTheorems
import MlKemNttTheorems
import MlKemTheorems
import X25519MlKem768
import X25519MlKem768Theorems
import IntegerEncoding
import IntegerEncodingTheorems
import Modes
import ModesCcm
import ModesCcmTheorems
import ModesGcm
import ModesGcmTheorems
import ModesTheorems
import NameConstr
import GeneralNames
import GeneralNamesTheorems
import NameConstrTheorems
import Poly1305
import Poly1305Theorems
import Punycode
import PunycodeTheorems
import Resources
import ResourcesTheorems
import Ripemd
import RipemdTheorems
import RsaVerify
import RsaVerifyTheorems
import Sha1
import Sha1Theorems
import Sha2
import Sha2Theorems
import Sha3
import Sha3Theorems
import SlhDsa
import SlhDsaTheorems
import Sm2
import Sm2Theorems
import Sm3
import Sm3Theorems
import tls.KeySchedule
import tls.KeyScheduleTheorems
import tls.CertificatePolicy
import tls.Messages.HelloChecks
import tls.Messages.Validation
import tls.Messages.ValidationTheorems
import tls.Connection
import tls.Alerts
import tls.Calls
import tls.Client
import tls.ClientComp
import tls.Config
import tls.Connection.Driver
import tls.Events
import tls.Messages
import tls.Messages.Authentication
import tls.Messages.ClientHello
import tls.Messages.Extensions
import tls.Messages.KeyExchange
import tls.Messages.Session
import tls.Random
import tls.Records.Input
import tls.Records.Keys
import tls.Records.Output
import tls.Connection.State
import tls.ConnectionTheorems
import tls.Wire
import tls.Wire.Presentation
import tls.Wire.PresentationTheorems
import tls.WireTheorems
import tls.Records.Protection
import tls.Records.ProtectionTheorems
import X25519
import X25519LadderTheorems
import X25519Theorems
import X509
import NameComparison
import NameComparisonTheorems
import X509Theorems

/-!
# The checks on every spec module

`#assert_spec_module` checks each module of `spec/`; `Audit` says what it checks.
-/

#spec_packages axm_spec
#theory_packages theory_primefield theory_ecgroup theory_ntt

-- spec/
#assert_spec_module Spec

-- spec-framework/
#assert_spec_module HostComp
#assert_spec_module Partial
#assert_spec_module Implementation

-- spec/symmetric-encryption/aes
#assert_spec_module Aes
#assert_spec_module AesFieldTheorems
#assert_spec_module AesTheorems

-- spec/symmetric-encryption/aesmodes
#assert_spec_module AesModesCcm
#assert_spec_module AesModesCcmTheorems
#assert_spec_module AesModesGcm
#assert_spec_module AesModesGcmTheorems

-- spec/encoding/asn1
#assert_spec_module Asn1
#assert_spec_module Asn1Theorems
#assert_spec_module Ber
#assert_spec_module BerTheorems

-- spec/encoding/asn1time
#assert_spec_module Asn1Time
#assert_spec_module Asn1TimeTheorems

-- spec/base
#assert_spec_module Block
#assert_spec_module BlockTheorems
#assert_spec_module Butterfly
#assert_spec_module Byte
#assert_spec_module ByteTheorems
#assert_spec_module CeilDiv
#assert_spec_module CeilDivTheorems
#assert_spec_module Endian
#assert_spec_module EndianTheorems
#assert_spec_module HashFunction
#assert_spec_module IntegerEncoding
#assert_spec_module IntegerEncodingTheorems
#assert_spec_module Notation
#assert_spec_module NotationTheorems
#assert_spec_module Padding
#assert_spec_module PaddingTheorems
#assert_spec_module ZMod
#assert_spec_module ZModTheorems

-- spec/algorithms
#assert_spec_module Algorithms.Hashes
#assert_spec_module Algorithms.Signatures
#assert_spec_module Algorithms.Keys
#assert_spec_module AlgorithmsTheorems

-- spec/encoding/calendar
#assert_spec_module Calendar
#assert_spec_module CalendarTheorems

-- spec/pki/keys
#assert_spec_module EcParameters
#assert_spec_module PssParameters
#assert_spec_module PublicKey
#assert_spec_module Signature
#assert_spec_module PublicKeyTheorems

-- spec/generated and spec/pki/oid-registry
#assert_spec_module OpenSslOidTable
#assert_spec_module OpenSslOidRegistry
#assert_spec_module OpenSslOidRegistryTheorems

-- spec/pki/certchain
#assert_spec_module Extensions
#assert_spec_module PathBuilding
#assert_spec_module CertChain
#assert_spec_module CertChainTheorems

-- spec/pki/certmatch
#assert_spec_module CertMatch
#assert_spec_module CertMatchTheorems

-- spec/symmetric-encryption/chacha
#assert_spec_module Chacha
#assert_spec_module ChachaTheorems

-- spec/curves/curve25519
#assert_spec_module Curve25519
#assert_spec_module Curve25519EdwardsTheorems
#assert_spec_module Curve25519Theorems

-- spec/drbg
#assert_spec_module Drbg
#assert_spec_module DrbgTheorems

-- spec/signature/dsa
#assert_spec_module Dsa
#assert_spec_module DsaTheorems

-- spec/curves/binary
#assert_spec_module BinaryCurves
#assert_spec_module EcBinary
#assert_spec_module EcBinaryTheorems

-- spec/curves/prime
#assert_spec_module PrimeCurves
#assert_spec_module EcCurve
#assert_spec_module EcCurveTheorems

-- spec/signature/ecdsa
#assert_spec_module BinaryEcdsa
#assert_spec_module BinaryEcdsaTheorems
#assert_spec_module Ecdsa
#assert_spec_module EcdsaDraws
#assert_spec_module EcdsaTheorems

-- spec/signature/ed25519
#assert_spec_module Ed25519
#assert_spec_module Ed25519Theorems

-- spec/signature/ed448
#assert_spec_module Ed448
#assert_spec_module Ed448PrimeTheorems
#assert_spec_module Ed448Theorems

-- spec/mac-kdf/hkdf
#assert_spec_module Hkdf
#assert_spec_module HkdfTheorems

-- spec/mac-kdf/hmac
#assert_spec_module Hmac
#assert_spec_module HmacTheorems

-- spec/hash/md5
#assert_spec_module Md5
#assert_spec_module Md5Theorems

-- spec/signature/mldsa
#assert_spec_module MlDsa
#assert_spec_module MlDsaTheorems

-- spec/key-exchange/mlkem
#assert_spec_module MlKem
#assert_spec_module MlKemAuxiliary
#assert_spec_module MlKemAuxiliaryTheorems
#assert_spec_module MlKemNttTheorems
#assert_spec_module MlKemTheorems

-- spec/key-exchange/x25519mlkem768
#assert_spec_module X25519MlKem768
#assert_spec_module X25519MlKem768Theorems

-- spec/symmetric-encryption/modes
#assert_spec_module Modes
#assert_spec_module ModesCcm
#assert_spec_module ModesCcmTheorems
#assert_spec_module ModesGcm
#assert_spec_module ModesGcmTheorems
#assert_spec_module ModesTheorems

-- spec/pki/nameconstr
#assert_spec_module NameConstr
#assert_spec_module NameConstrTheorems
#assert_spec_module GeneralNames
#assert_spec_module GeneralNamesTheorems

-- spec/mac-kdf/poly1305
#assert_spec_module Poly1305
#assert_spec_module Poly1305Theorems

-- spec/encoding/punycode
#assert_spec_module Punycode
#assert_spec_module PunycodeTheorems

-- spec/pki/resources
#assert_spec_module Resources
#assert_spec_module ResourcesTheorems

-- spec/hash/ripemd
#assert_spec_module Ripemd
#assert_spec_module RipemdTheorems

-- spec/signature/rsaverify
#assert_spec_module RsaVerify
#assert_spec_module RsaVerifyTheorems

-- spec/hash/sha1
#assert_spec_module Sha1
#assert_spec_module Sha1Theorems

-- spec/hash/sha2
#assert_spec_module Sha2
#assert_spec_module Sha2Theorems

-- spec/hash/sha3
#assert_spec_module Sha3
#assert_spec_module Sha3Theorems

-- spec/signature/slhdsa
#assert_spec_module SlhDsa
#assert_spec_module SlhDsaTheorems

-- spec/signature/sm2
#assert_spec_module Sm2
#assert_spec_module Sm2Theorems

-- spec/hash/sm3
#assert_spec_module Sm3
#assert_spec_module Sm3Theorems

-- spec/tls
#assert_spec_module tls.Alerts
#assert_spec_module tls.Calls
#assert_spec_module tls.Client
#assert_spec_module tls.ClientComp
#assert_spec_module tls.Config
#assert_spec_module tls.Connection
#assert_spec_module tls.Connection.Driver
#assert_spec_module tls.Connection.State
#assert_spec_module tls.ConnectionTheorems
#assert_spec_module tls.Events
#assert_spec_module tls.KeySchedule
#assert_spec_module tls.KeyScheduleTheorems
#assert_spec_module tls.Messages
#assert_spec_module tls.Messages.Authentication
#assert_spec_module tls.Messages.ClientHello
#assert_spec_module tls.Messages.Extensions
#assert_spec_module tls.Messages.KeyExchange
#assert_spec_module tls.Messages.Session
#assert_spec_module tls.CertificatePolicy
#assert_spec_module tls.Messages.HelloChecks
#assert_spec_module tls.Messages.Validation
#assert_spec_module tls.Messages.ValidationTheorems
#assert_spec_module tls.Random
#assert_spec_module tls.Records.Input
#assert_spec_module tls.Records.Keys
#assert_spec_module tls.Records.Output
#assert_spec_module tls.Records.Protection
#assert_spec_module tls.Records.ProtectionTheorems
#assert_spec_module tls.Wire
#assert_spec_module tls.Wire.Presentation
#assert_spec_module tls.Wire.PresentationTheorems
#assert_spec_module tls.WireTheorems

-- spec/key-exchange/x25519
#assert_spec_module X25519
#assert_spec_module X25519LadderTheorems
#assert_spec_module X25519Theorems

-- spec/pki/x509
#assert_spec_module X509
#assert_spec_module X509Theorems
#assert_spec_module NameComparison
#assert_spec_module NameComparisonTheorems
