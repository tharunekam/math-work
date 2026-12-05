import Init
namespace W386SixCover.Data

def cup3 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0xbc036dbef030ca201a280200 else (if q < 2 then 0x7fdfff015c15d779c0aafb6f else 0xf7ffc0aaaebaffffef03f7fe)) else (if q < 5 then (if q < 4 then 0x76dbffebff7fbc0575ffffbf else 0xfff036797dffffeffffff00b) else (if q < 6 then 0xf9fffffc0a776d7dffffafff else 0x30d7df7dffdf)))
  (word >>> (6*(j &&& 15))) &&& 63

def cup4 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0xa00000000000402000200000 else (if q < 2 then 0x514504000000000000008a28 else 0xd3490002a2aa2a8aaa000550)) else (if q < 5 then (if q < 4 then 0x41a49a08a28a00000814c14 else 0xca20000941265b25b4da6000) else (if q < 6 then 0x69e71e3800200910634f24b0 else 0x810a5453df)))
  (word >>> (6*(j &&& 15))) &&& 63

def cap4 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0x400002030000145000940000 else (if q < 2 then 0x8aaaba000032ebae80010490 else 0x2cb6c0000005557555000000)) else (if q < 5 then (if q < 4 then 0x8365241775d75c0000008243 else 0x35d000028e10a0984b259000) else (if q < 6 then 0x8618e1c40000128f14b0d94f else 0x120b0abac20)))
  (word >>> (6*(j &&& 15))) &&& 63

def cap5 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0x400000000000005000000000 else (if q < 2 then 0x2000000000080400000000 else 0x80000000000000010000000)) else (if q < 5 then (if q < 4 then 0x80400000000000 else 0x0) else (if q < 6 then 0x20000000000000200000000 else 0x820020)))
  (word >>> (6*(j &&& 15))) &&& 63

def depth3 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0x326b8e807dd740d75037000 else (if q < 2 then 0x6b8e80fffe9ae3a017c9a61a else 0x61a01557f7f26986808ebefa)) else (if q < 5 then (if q < 4 then 0x7d7fdfc9a61e02b7c3adbe9a else 0x7c0a7dadd06b6fa698680dff) else (if q < 6 then 0xc9be7b03fb7dbdd1ff7fa79c else 0x33fe9ffbff3efb)))
  (word >>> (6*(j &&& 15))) &&& 63

def depth4 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0x12430000145000940000000 else (if q < 2 then 0x430000a9a690c00010490400 else 0x40001154541241000082a29a)) else (if q < 5 then (if q < 4 then 0x4d51d249040000a0c12ca690 else 0xa7929104b21a410000d92) else (if q < 6 then 0x490c0002cb7d29114f21a410 else 0x33829c62c618c0)))
  (word >>> (6*(j &&& 15))) &&& 63

def depth5 (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 3 then (if q < 1 then 0x140000000000000 else (if q < 2 then 0x92000000010000000 else 0x10000400000000002080)) else (if q < 5 then (if q < 4 then 0x400092000000002000082000 else 0x492) else (if q < 6 then 0x8000000000000000 else 0x20820000800000)))
  (word >>> (6*(j &&& 15))) &&& 63

def signs (i : Nat) : Nat :=
  let j := i
  let q := j >>> 4
  let word : Nat := (if q < 14 then (if q < 7 then (if q < 3 then (if q < 1 then 0x9659471c5c328b28a268a288 else (if q < 2 then 0xaaa34d34d9659679e534d34d else 0x8208051451659651c716aaa8)) else (if q < 5 then (if q < 4 then 0x1459659471c5550410400800 else 0xf3ef95514514534534d24145) else (if q < 6 then 0xaaa34d34d9659679e5fdff9e else 0xabaebaebaa92c9a61a2a2aa8))) else (if q < 10 then (if q < 8 then 0x9659659679e5aaaaaaaaaaaa else (if q < 9 then 0xf3ef94d14d34d34d34d24165 else 0x534d3482aebaeb8eaafbefbe)) else (if q < 12 then (if q < 11 then 0xa0db6db659659e7855575574 else 0xebaeb8eaa430638e28828a28) else (if q < 13 then 0xb5de18e38a20aaaaaaa2aaaa else 0x9679e52c924b2ca28828a545)))) else (if q < 21 then (if q < 17 then (if q < 15 then 0xd96d36db6db4da6165965965 else (if q < 16 then 0x8aaabaebaeaafbefbefbef94 else 0x2cb69a69a2955755765b4db6)) else (if q < 19 then (if q < 18 then 0x8e0d965d75d759659658a1c3 else 0xc328b2cb0ca2165965965867) else (if q < 20 then 0xabaebaeaaebaebae3ae90c92 else 0x69a69a2955755724b0cb28aa))) else (if q < 25 then (if q < 23 then (if q < 22 then 0xd925d75d749249248a0c32cb else 0x907184a712d104b6da69868a) else (if q < 24 then 0x59e71e3b67bcf8e34d34d965 else 0xaa2ba6b868af9ef9ef3e394)) else (if q < 27 then (if q < 26 then 0x2cb69a61a29555d75e79c78e else 0x68a5965d77df79e79e78a3c3) else (if q < 28 then 0x7de79c78e25d2dd04b6da698 else 0xc35d3dd34f)))))
  (word >>> (6*(j &&& 15))) &&& 63

end W386SixCover.Data
