import Resolution



namespace W9061608.GraphResolution.Hamilton7



private def clauses0 : Array Nat := #[0x405870404,0x405872c04,0x405822c04,0x403822c04,0x2c3822c04,0x3c2ad03,0x842ad03,0x5c7ad03,0x847ad03,0x84bad03,0x425c2ba04,0x446052e04,0x484823004,0x4c2be03,0x942be03,0x7053203,0x5b302,0xeb302,0x504873404,0xa47c203,0x3860b3604,0x64bc403,0x74bc403,0x509113804]
private def clauses1 : Array Nat := #[0x509103804,0x508903804,0x488903804,0x951b903,0xa52b903,0xe57ad03,0xd58ad03,0xdd8ad03,0xe58ad03,0xdd9ad03,0xe59ad03,0xe5aad03,0xdd9af03,0xe59af03,0xe5aaf03,0xe5ab103,0x17ad02,0x1ead02,0xfd68503,0x1faf02,0x10d68f03,0xedca103,0x22b902,0x28b02]
private def clauses2 : Array Nat := #[0x79302,0x5cc8503,0x10a502,0x8518503,0x78b02,0x79902,0x109902,0xba302,0x78502,0x5ce8503,0x5d28503,0x108f02,0x5d48f03,0x8549703,0x59302,0xc8b02,0x8d49903,0x99d02,0x12a902,0x129d02,0xea902,0x5881c0e04,0x8163803,0x40b1c8f04]
private def clauses3 : Array Nat := #[0x102c02,0x2d64d070505,0x5a8223260d1c8e08,0x816b903,0x708168f04,0x1c20783969606,0x2001,0xb4b3303,0x1664b421c05,0x2d01,0x44497a804,0x1601,0x3301,0x0]
private def clauses (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then clauses0 else clauses1) else (if k < 3 then clauses2 else clauses3))[i%24]?.getD 0



private def hints0 : Array Nat := #[0x1a740db8105,0xcbc6e09c4506,0x128f2cb85b704e1ab40a,0x947b916dd8815e0e3c60b,0x220f5e486aa06,0xe1218f85b72a00ec90a,0x1b18c028b6ad252e448119d0d,0x10946a1c7c3304d6340a,0x84a40343e2181ca97800b,0x423465bcd53325c809,0x369c508a105,0x18ca73e3e51f8f08,0x3c4a20818ca0d09e2434e0c,0x98bb224ee42807,0x90a0f89486ab16cdb2f08ee7510f,0x12977ac85b7a6da7100a,0x2724ec63e1e5975414b4bbd64de9ce11]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 7 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-69)
  unpack 7 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 69 85 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 69, Satisfies σ (db i)) : False :=
  refutation db hintsAt 69 85 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Hamilton7

