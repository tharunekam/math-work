prelude
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.List.Erase
import Init.Data.Nat.Bitwise.Basic
import Init.Tactics
namespace FastReal
def fastValue (c n i : Nat) : Nat :=
  let w := (c >>> 1) % 16384
  let x := c >>> 15
  if c%2=0 then (x >>> (w*i)) % 2^w else
  let lo := if i=0 then 0 else (x >>> (w*(i-1))) % 2^w
  let hi := (x >>> (w*i)) % 2^w
  (x >>> (n*w+lo)) % 2^(hi-lo)

def wlearn75 : Array Nat := #[0x1150ca1cb6e57c1c2d56ed5e140b523e036880bb7d6d6588852ee4e0daf6c1914aea2fb0da736ec6970dba8bf67cbbd8ac06051bad47c3f0b9961a14ba96fb0d1562b6d6dcaf430b60a6b37821915ef42e6841a78b29b2ddc2d856a0cb998d194630d57f53c5ae7f15fcd0834f16535fc59399b2f731c67c1c38d78494e2b86fa8733ee2719caf27284411e2215508823dfeb4310d3a39b83fee339a2215508b6e579111a2ab762bcf0376cebc78d548f87abe782c7384f2bd66dc5542208fc737239ae7acdb8aa845b72becb77146420b66534185903d5ff17a3b984de6e1eb078a32105b329a46ce510f5fa395f7b719165157183faaef3c936568ac837d2d757ea653ee4d471868fc5d8b766a6ca167a9d4b8884f41b631a5508a0bd0ee0ec110017,0x1c3157183c55fa395e9245af59efb3e5a58ffe17328329a3a157e8e57b5e380b9366df7caf3ddf157e8e57e2d6739b8c8e2b6d3f183f145432c90f766da89434b23d86f55f94020ce10dc56da7196487e5b9f183f0c55fa395f8742e7c60fdf150cb243e84411f5a0d4a5b59c270f4d3ae68bee978aa84411e076e5e0a4e03cb85b97fc5f59ac0379da1e4fe3889573c7c3edc7e2f3e0dce77c88df1df88eab4a6fa73dc618b6f0f0cc12b21f9cefdb0bb2453ae7b313988c7543bb455422db95e97e61d8df8bded47c3e4ec5982eec597adb4aa7cccd9491ea1cc027a2ec1c3b5e668c6d6f2ad516961039c43125188d0de15a1d0258017,0x1df53f9d3bea35145ff2763a7f92391fc910a9e38884ebc63bf92265fc91550452179be4f5763259b8d73e9b30e6dd3c829e07e40697aa8229fb3dfe7b0ff2444ed9dbde38c59ac4c0c4f1c0ac7c1a9cc29b1c8b8c889ce32319e4a24e20d083e2ae323158ab9b1154aa683f231571918ec55c6462ca719557a23fa5e1765d1f29c1ee7b1e9598e317fdcd5950116be2ec35ab4ab2a4a7294a1e7b9a85d9343c0ac1a0015,0x3c1a58dd2f1693af41dba1c1d23da76ad4bb2a43cccfdc8bce49651c948e49470eb35a925cad20ec4bc2498ea1d8d376491d738e79c7aceeb6933141e91ce75199491e338022]
def rice (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, x, prev =>
    if x <= 1 then [] else
    let z := ((x ^^^ (x-1))+1).log2-1
    let u := x >>> (z+1)
    let v := prev + (z <<< w) + u % (2^w)
    v :: rice w n (u >>> w) (v+1)
def decodeRice (fuel x : Nat) := rice (x % 16) fuel (x / 16) 0

def code (i : Nat) := fastValue (wlearn75.getD ((i/32)%4) 0) 32 (i%32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactOriginalCode : code 9696 = 0x3c67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactOriginalClause : decodeRice 29 (code 9696) = [241] := by decide +kernel
#print axioms exactOriginalCode
#print axioms exactOriginalClause
end FastReal
