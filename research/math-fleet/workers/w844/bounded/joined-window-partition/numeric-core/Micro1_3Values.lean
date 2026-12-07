module
public import SparseMaskValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_3
def primes0 : List Nat := [839,853,857,859,863,877]

def r1 := rough3 - removedBits 6 0x1b6835f06b60d641aa8347

def m1 := mask1_3 - removedBits 65 0x7fdbfeb3f063c51f5d0e829c74778f6e64d97ba7df3c562bec24d7f6aea1dc14b5fb5ebeb8ad46f9b4934125d04a9a8a9113061ccc1837afcec05d62bac271c4d09d861b0a85f06bb456a4a9e053a8a06d345a6734af07ffcf631e0a398a71b8e161aaf32e252ec9fc92c622c4307055809e809aa0a0010e80a5

def primes1 : List Nat := [881,883,887,907,911,919]

def r2 := r1 - removedBits 6 0x1cb838f07160ddc1b98371

def m2 := m1 - removedBits 61 0x7e37fbcde96fd0e790cee17cd477f6efdbdf93a3b3456e540ca33945b0ff60e7bc076a4ebd95799ad1d508a9b14fa89abf315e4dec8c190bd19f62a7c53983b906a9e153a957404e2e5bc1b37f65a8bfd179eae664a648e8101496f627384a148c90fd81c3e31245af888b0ae014682388429

def primes2 : List Nat := [929,937,941,947,953,967]

def r3 := r2 - removedBits 6 0x1e383b907660eb41d483a1

def m3 := m2 - removedBits 41 0x7de2fa5fd15790b71f4e2d7aac32e8e340c49f826af47daeeb0735f568fb50df9ed92e9637dc4177f52f931ef338c26ca8d3ed7b12770498691fce9e9d012d86534c9de92fc223438d44d403ae

def primes3 : List Nat := [971,977,983,991,997,1009]

def r4 := r3 - removedBits 6 0x1f883e507be0f5c1e883cb

def m4 := m3 - removedBits 57 0x7b5af39fe51fbc1f74febe1d5db990edd4dac58f5b130e18fc0557fc6f5b5e90b8bf632ec13d4f4a993510a6ed4b5b92d11df22cec0087f7cf7a9e723c3777bec90d89aaab74e8a9b812a8a4a546f47cc8f471dbc36b66a74c84123c1cd632e037406c90b5a114417c0279

def primes4 : List Nat := [1013,1019,1021,1031,1033,1039]

def r5 := r4 - removedBits 6 0x2078409080e0ff41fd83f5

def m5 := m4 - removedBits 58 0x3efc7daafb19f45fcd0f5f3eb7bc6db8d6f0eacae988370575de4bb27685acacd890a90345fa70e4c63943f24d6317c2348463058a091c0367a34e551b17354d6a10bfe97342e4d5a7ea9cd51ba8ed479a89710951a4331925aa89381249221c39306570acb14f419fc32904f9

def primes5 : List Nat := [1049,1051,1061,1063,1069,1087]

def r6 := r5 - removedBits 6 0x21f842d084e109420d8419

def m6 := m5 - removedBits 39 0x1fe6fdc17b19f129cd437646979ce0b9532f2e5d63ad434a72905d0a69ceb2bf652b46d887d30f91fdbad3d54dea4592d824e24316831cea19a22325454d087a8d9b10ee10e01db8114

def primes6 : List Nat := [1091,1093,1097,1103,1109,1117]

def r7 := r6 - removedBits 6 0x22e8455089e11242228443

def m7 := m6 - removedBits 53 0x7f51fde1ee6bb1b75e5e79dc76762ae91fd2159bff2f8e577c3397e32e045a30b1e55276961cfec9ea92fce5cec2ff8124fbd1f583d7d73cee4c5b09359e5a18ace5492a8c34de88f89050a0313f3e79a8d4a9a252e324d5896b119b15f8294049084cc

def primes7 : List Nat := [1123,1129,1151,1153,1163,1171]
end Micro1_3
end W844MiddleSlice4_1.RowCertificate
