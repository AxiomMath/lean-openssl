module

public import RsaPss.Proofs.PM

@[expose] public section

namespace RsaPss.Proofs.Inverter

open PM

def block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (block rest)

def lit (r : Nat) (n : Nat) : Stmt := .const r (.num n)

def litBytes (r : Nat) (b : List UInt8) : Stmt := .const r (.bytes b)

@[simp] abbrev rN : Nat := 0
@[simp] abbrev rE : Nat := 1
@[simp] abbrev rY : Nat := 2
@[simp] abbrev rIn : Nat := 3
@[simp] abbrev rOut : Nat := 4
@[simp] abbrev rRes : Nat := 5
@[simp] abbrev rTries : Nat := 7
@[simp] abbrev c0 : Nat := 10
@[simp] abbrev c1 : Nat := 11
@[simp] abbrev cL : Nat := 12
@[simp] abbrev cK : Nat := 13
@[simp] abbrev cEm : Nat := 14
@[simp] abbrev cMLen : Nat := 15
@[simp] abbrev cB : Nat := 16
@[simp] abbrev cBL : Nat := 17
@[simp] abbrev cUnused : Nat := 19
@[simp] abbrev c256 : Nat := 20
@[simp] abbrev cBC : Nat := 21
@[simp] abbrev cZeros8 : Nat := 22
@[simp] abbrev cByte1 : Nat := 23
@[simp] abbrev cByte0 : Nat := 24
@[simp] abbrev cL8 : Nat := 25
@[simp] abbrev c2L8 : Nat := 26
@[simp] abbrev cPs : Nat := 27
@[simp] abbrev cPadL : Nat := 28
@[simp] abbrev cL1 : Nat := 29
@[simp] abbrev c4 : Nat := 31
@[simp] abbrev cEmpty : Nat := 32
@[simp] abbrev c8 : Nat := 33
@[simp] abbrev cBits : Nat := 34
@[simp] abbrev cMLen1 : Nat := 35
@[simp] abbrev cBLm : Nat := 36
@[simp] abbrev cMaxMask : Nat := 37
@[simp] abbrev c2L2 : Nat := 38
@[simp] abbrev c2 : Nat := 120
@[simp] abbrev c16385 : Nat := 121
@[simp] abbrev c3073 : Nat := 122
@[simp] abbrev c65 : Nat := 123
@[simp] abbrev cByteBC : Nat := 124
@[simp] abbrev c7 : Nat := 125
@[simp] abbrev cTop : Nat := 126

def setup (L tries : Nat) : Stmt := block [
  lit c0 0, lit c1 1, lit c2 2, lit c4 4, lit c7 7, lit c8 8, lit c256 256, lit cBC 0xbc,
  lit cL L, .op cL8 .add [cL, c8], .op 106 .mul [c2, cL], .op c2L8 .add [106, c8],
  .op cL1 .add [cL, c1], .op c2L2 .add [106, c2],
  lit c16385 16385, lit c3073 3073, lit c65 65, lit 107 (2 ^ 32), .op cMaxMask .mul [107, cL],
  litBytes cZeros8 (List.replicate 8 0), litBytes cByte1 [1], litBytes cByte0 [0],
  litBytes cByteBC [0xbc], litBytes cEmpty [], .op cPadL .i2osp [c0, cL],
  lit rTries tries,
  .op cBits .bits [rN],
  .op 100 .add [cBits, c7], .op cK .div [100, c8],
  .op 101 .sub [cBits, c1], .op 102 .add [101, c7], .op cEm .div [102, c8],
  .op 108 .add [101, c0], lit cTop 1, .loop 108 c1 (.op cTop .mul [cTop, c2]),
  .op cMLen .sub [cEm, cL1],
  .op 103 .add [cMLen, cL], .op 104 .sub [103, c1], .op cB .div [104, cL],
  .op cBL .mul [cB, cL],
  .op 105 .mul [c8, cEm], .op cUnused .sub [105, 101],
  .op cPs .sub [cEm, c2L2],
  .op cMLen1 .sub [cMLen, c1],
  .op cBLm .sub [cBL, cMLen]]

def copy (dst src : Nat) : Stmt := .op dst .append [src, cEmpty]

def sampleRep (c b : Nat) : Stmt := block [
  .op b .add [c0, c0],
  lit (b + 3) 1,
  .loop rTries (b + 3) (block [
    .sample (b + 1) rN,
    .op (b + 2) .mulPowMod [c, b + 1, rE, rN],
    .op (b + 6) .lt [b + 2, cTop],
    .op (b + 7) .mod [b + 2, c256],
    .op (b + 8) .eq [b + 7, cBC],
    .op b .mul [b + 6, b + 8],
    .ite b .skip (block [
      .op (b + 2) .sub [rN, b + 2],
      .op (b + 6) .lt [b + 2, cTop],
      .op (b + 7) .mod [b + 2, c256],
      .op (b + 8) .eq [b + 7, cBC],
      .op b .mul [b + 6, b + 8],
      .op (b + 4) .sub [rN, b + 1],
      .op (b + 8) .lt [b + 4, rN],
      .op (b + 1) .mul [b + 8, b + 4]]),
    .op rTries .sub [rTries, c1],
    .op (b + 3) .eq [b, c0]])]

def program (y salt b : Nat) : Stmt := block [
  .op (b + 2) .i2osp [y, cEm],
  .op (b + 3) .take [cMLen, b + 2],
  .op (b + 4) .drop [cMLen, b + 2],
  .op (b + 5) .append [b + 4, cPadL],
  .op b .take [cL, b + 5],
  .op (b + 6) .i2osp [c0, cPs],
  .op (b + 7) .append [b + 6, cByte1],
  .op (b + 8) .append [b + 7, salt],
  .sampleBytes (b + 9) cBL,
  .op (b + 10) .append [b + 9, cByte0],
  .op (b + 11) .take [c1, b + 10],
  .op (b + 12) .clearTop [cUnused, b + 11],
  .op (b + 13) .xor [b + 11, b + 12],
  .op (b + 14) .i2osp [c0, cMLen1],
  .op (b + 15) .append [b + 13, b + 14],
  .op (b + 16) .drop [cMLen, b + 9],
  .op (b + 17) .append [b + 15, b + 16],
  .op (b + 18) .xor [b + 8, b + 3],
  .op (b + 19) .i2osp [c0, cBLm],
  .op (b + 2) .append [b + 18, b + 19],
  .op (b + 1) .xor [b + 2, b + 17]]

def insertBlocks (h mask b : Nat) : Stmt := block [
  .op b .add [c0, c0],
  .loop cB c1 (block [
    .op (b + 1) .i2osp [b, c4],
    .op (b + 2) .append [h, b + 1],
    .op (b + 3) .mul [b, cL],
    .op (b + 4) .drop [b + 3, mask],
    .op (b + 5) .append [b + 4, cPadL],
    .op (b + 6) .take [cL, b + 5],
    .op (b + 7) .append [b + 6, cByte0],
    .insert 0 (b + 2) (b + 7),
    .op b .add [b, c1]])]

def hashFresh : Stmt := block [
  .sampleBytes 66 cL,
  .op 67 .append [66, cByte0],
  .insert 0 rIn 67,
  copy rOut 66]

def hashEmbed : Stmt := block [
  .op 60 .drop [cL8, rIn],
  program 52 60 70,
  .op 61 .i2osp [51, cK], .op 62 .i2osp [52, cK],
  .op 63 .append [70, cByte1], .op 64 .append [63, 61], .op 65 .append [64, 62],
  .insert 0 rIn 65,
  .insert 1 62 61,
  insertBlocks 70 71 90,
  copy rOut 70]

def hashMiss : Stmt := block [
  .op 43 .length [rIn], .op 44 .eq [43, c2L8],
  .op 45 .take [c8, rIn], .op 46 .eq [45, cZeros8],
  .op 47 .mul [44, 46],
  .op 50 .add [c0, c0],
  .ite 47 (sampleRep rY 50) .skip,
  .ite 50 hashEmbed hashFresh]

def hash : Stmt := block [
  .lookup 41 0 rIn,
  .op 40 .eq [41, c0],
  .ite 40 hashMiss (block [.op 42 .append [41, cPadL], .op rOut .take [cL, 42]])]

def hashCall (dst arg : Nat) : Stmt := block [copy rIn arg, hash, copy dst rOut]

def signEmbed : Stmt := block [
  program 142 130 150,
  .op 134 .append [150, cByte0],
  .insert 0 133 134,
  insertBlocks 150 151 180,
  .op rOut .i2osp [141, cK]]

def sign : Stmt := block [
  .sampleBytes 130 cL,
  hash, copy 131 rOut,
  .op 132 .append [cZeros8, 131], .op 133 .append [132, 130],
  sampleRep c1 140,
  .ite 140 signEmbed (copy rOut cEmpty)]

def mgfLoop : Stmt := block [
  copy 233 cEmpty, .op 234 .add [c0, c0],
  .loop cB c1 (block [
    .op 235 .i2osp [234, c4], .op 236 .append [228, 235],
    hashCall 237 236,
    .op 233 .append [233, 237],
    .op 234 .add [234, c1]])]

def verifyDB : Stmt := block [
  .op 238 .take [cMLen, 233],
  .op 239 .xor [226, 238], .op 240 .clearTop [cUnused, 239],
  .op 241 .take [cPs, 240], .op 242 .i2osp [c0, cPs], .op 243 .eq [241, 242],
  .op 244 .drop [cPs, 240], .op 245 .take [c1, 244], .op 246 .eq [245, cByte1],
  .op 247 .mul [243, 246],
  .ite 247 (block [
    .op 248 .length [240], .op 249 .sub [248, cL], .op 250 .drop [249, 240],
    .op 251 .append [cZeros8, 221], .op 252 .append [251, 250],
    hashCall 253 252]) .skip]

def verify : Stmt := block [
  .op 202 .length [201], .op 203 .lt [cK, 202],
  .ite 203 .skip (block [
    .op 204 .os2ip [201],
    .op 205 .mod [rN, c2], .op 206 .eq [205, c1],
    .op 207 .lt [rE, rN], .op 208 .lt [cBits, c16385],
    .op 209 .lt [cBits, c3073], .op 210 .bits [rE], .op 211 .lt [210, c65],
    .op 212 .add [209, 211], .op 213 .lt [c0, 212],
    .op 214 .lt [204, rN],
    .op 215 .mul [206, 207], .op 215 .mul [215, 208], .op 215 .mul [215, 213],
    .op 215 .mul [215, 214],
    .ite 215 (block [
      .op 216 .powMod [204, rE, rN],
      .op 218 .i2osp [216, cEm],
      .op 219 .length [218], .op 220 .eq [219, cEm],
      .ite 220 (block [
        hashCall 221 200,
        .op 222 .lt [cEm, c2L2],
        .ite 222 .skip (block [
          .op 223 .sub [219, c1], .op 224 .drop [223, 218], .op 225 .eq [224, cByteBC],
          .ite 225 (block [
            .op 226 .take [cMLen, 218],
            .op 227 .drop [cMLen, 218], .op 228 .take [cL, 227],
            .op 229 .clearTop [cUnused, 226], .op 230 .eq [229, 226],
            .op 231 .lt [cMaxMask, cMLen],
            .op 232 .eq [231, c0], .op 232 .mul [230, 232],
            .ite 232 (.seq mgfLoop verifyDB) .skip]) .skip])]) .skip]) .skip])]

def invertByFactor (p b : Nat) : Stmt := block [
  .op b .div [rN, p], .op (b + 1) .sub [p, c1], .op (b + 2) .sub [b, c1],
  .op (b + 3) .mul [b + 1, b + 2], .op (b + 4) .gcd [b + 1, b + 2],
  .op (b + 5) .div [b + 3, b + 4],
  .op (b + 6) .modInv [rE, b + 5],
  .op rRes .powMod [rY, b + 6, rN]]

def result : Stmt := block [
  .op 260 .eq [rY, c0],
  .ite 260 (.op rRes .add [c0, c0]) (block [
    .op 261 .gcd [rY, rN], .op 262 .eq [261, c1],
    .ite 262 (.ite 203 (.op rRes .add [c0, c0]) (block [
      .op 263 .os2ip [201], .op 264 .powMod [263, rE, rN],
      .op 265 .i2osp [264, cK], .lookup 266 1 265, .op 267 .eq [266, c0],
      .ite 267 (.op rRes .add [c0, c0]) (block [
        .op 268 .os2ip [266],
        .op 279 .gcd [268, rN], .op 280 .eq [279, c1],
        .ite 280
          (block [.op 281 .modInv [268, rN], .op 282 .mul [263, 281], .op rRes .mod [282, rN]])
          (invertByFactor 279 285)])]))
      (invertByFactor 261 290)])]

def finish : Stmt := block [copy 200 rIn, copy 201 rOut, verify, result]

def tries (L qSign qHash : Nat) : Nat :=
  256 * (Nat.sqrt (8 * L * 7 / 10) + Nat.sqrt (qHash + 2 * qSign + 2) + 2) ^ 2

def prog (L qSign qHash : Nat) : Prog where
  hash := hash
  sign := sign
  setup := setup L (tries L qSign qHash)
  finish := finish

end RsaPss.Proofs.Inverter
