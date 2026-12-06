import W51BlackSeparated
import Rule30Gap16Spacetime

/-! All eleven unlisted bursts of length at most six have two actual
singleton occurrences with opposite first-eastern colors at the same
white tick. The complete surrounding burst is present in both cases. -/

namespace W51.BlackBurstWitness

open W51.BlackSeparated W51.Word13 W51.Gap16Packed.Spacetime

private def badLength (i : Nat) := (0x1b6db6b6d >>> (3*i))%8
private def badWord (i : Nat) := (0x1e38a482304282304 >>> (6*i))%64
private def whiteTick (i : Nat) := (0x16cb24924 >>> (3*i))%8
private def entry (i : Nat) (b : Bool) :=
  (0xcc9d77e932a1ac525cc22d85f594ca2047aef1e6300a123cbea0ddc454ef10c3f9ce802d85f594ca300a123cbea0ddc24cc010c3f4310f >>> (20*(2*i+b.toNat)))%1048576
private def age (i : Nat) (b : Bool) := entry i b%1024
private def index (i : Nat) (b : Bool) := entry i b/1024

private def stepRow (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)
private def advance : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => advance n (stepRow x)
private def anchor : Nat → Nat
  | 0 => 0x1
  | 1 => 0x10385e713
  | 2 => 0x100a90c4622f1e713
  | 3 => 0x10352c2fa48298097e2f1e713
  | 4 => 0x10002edfa2fb22e15421d7e17e2f1e713
  | 5 => 0x10387fb2f19a7d853d0d8be8cd32e7e17e2f1e713
  | 6 => 0x100aa5dc166e08ea082d948dd33d672f5062e7e17e2f1e713
  | 7 => 0x10351ec2412bcfd79c45d0c3d433a142f9dbce2bd062e7e17e2f1e713
  | 8 => 0x10001d316f2c8dfd9dcb206e48feccebb5b2fc88c5462e2bd062e7e17e2f1e713
  | 9 => 0x10384f9b19b8df31ef6a84b8087d118c8496c442149e89ad21462e2bd062e7e17e2f1e713
  | 10 => 0x100a86ff66f5a661ae83969ba7dc60cf66a89d366029da495983174d21462e2bd062e7e17e2f1e713
  | 11 => 0x10353ea6b0faee7d1403bf09a689edad0a325ef0394719ea01014732aafd974d21462e2bd062e7e17e2f1e713
  | 12 => 0x10003cfc660c55b15e67dbf7b7bb6803efc8005ef1313430551f8dfe163eaafaaafd974d21462e2bd062e7e17e2f1e713
  | 13 => 0x103865a7b2b122b81195887aefdbb8545de26431fc4e3cd8609c76d074a0bc581afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 14 => 0x100abc33682c45d28be3a2202665d8eceff191eee32e462713c9578a9f4e2564d33614f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 15 => 0x1035034f6f239cdf9ad772fbe9255f1ed60c845de72cb252ea055063602cf2497d63d02d892314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 16 => 0x1000001223f3b1a19dbe6c38919425dd950a49982e47cf9ff437645e3a131faf5087af48c21f969053a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 17 => 0x10385e6514fb3641fec2209fc5ea169f52af5b31de77979a8aaeb592a4dbeb6f63a2f2a842da1e51de82796853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 18 => 0x100a90d5e790abe8f73655fff95db1fe131800e49d5d3664521baafdaf2ce1a4a8ca3cee813c1767d6ac0c202944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 19 => 0x10352c3be3b7a67348f0d76b38f8d7fb6498b4e9a3e3ec818672646687cc18979cb97752d772e2a0a93256f5897ce57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 20 => 0x10002ecc4a83f6fe1f29a6bcf3ff2942db9cc9f275789bde43dfb6cbe66a465236463e88da0297cf13a936f63d8bf4c00658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 21 => 0x10387fa3cc821faae895ac15e71c9fa7f67ae8f95ab87133b35dccef9aee5db78d99fda0d3e4d13951f613d5088276d3805d09fbe658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 22 => 0x100aa5cdcfcb7919ebce9c33e379639cd11f9330e3ea5e6ccb15d1340fac833dcf4126ffcf0e8f1659bb393823ba1222b1d1cacbe263023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 23 => 0x10351ed1e6156c13bfdf81765e52052c6d662245278b3bdb1d59051e1976ca9479e54cc1a9a2e8039c08d2399bee9438e24ecc8037e6878f3a34023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 24 => 0x10001d241619dd4f3012e7b99c91c5c9db0646cc87dab6acddd35369eedffcd062814c5e3885221fe92280338769f011cfda36d2a5a4e34da3870f8aa3e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 25 => 0x10384f8797ca393293b9f75d69a4e380ec34e2f67f291eccf85608cace3b667cabacef4e8eb21907614d513148b90d188ecf33f5f91159284ebc3cb42f1b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 26 => 0x100a86ec5a93e614ac2bf07bf15205cbf865133b3218aeeb1f73d30b1c72f4122a8a15049bbe65897eac625ab5a7d3f7f0f7f1dfa6033f0a46d3cb301218dee3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 27 => 0x10353ebe3d19e6ad7039f9cf9e054af249f1bf0ff756ac28e712108bb4e140057b92ce3f96cc6905a15368a0f05b8109a37a2f46bb3716e24448ba77717dd220c02c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 28 => 0x10003ceb917a71911bccc6882de1c322b7c64ae3a290416cbe081460a61f9d52b910a889748a302ce6e6adca0f6a2a35a9fb87dd89281742743cc60e6e23f6d5923e8cd7772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 29 => 0x103865b8a045b84103ddc5c92ddd8129cd3778795c6a5c44900d2b8e9aa635c357368a25cc041734f4341314b3ea2eb9e706ab2efb50c7c6f4787c15ecf522dd921153e154e61e1e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 30 => 0x100abc2c95149655f854fdcdc965b3df1a6d15e343f459b88873b3698e5c89c690a9425d2daef72aea12cb186bef1f92837e6b20d130f17da828dca2036afcc13b8e59cdc7aefc34ce1e291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 31 => 0x1035035f2219ad8780bd7a1ae417f91c35427c38f5b93bf891debb828482574c72625569506ce5ad235864f1371c1e29696c42801f6e10deeb04c282cdba340a54c5b6c4adb1618737f3c407e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 32 => 0x1000000d9d5bacad1f4ed9f394be59e3b8aaa2a678a6493f8b76cd7016b3b9a384ad0068b9c1c80a50c02af16ad213296f3ec966fda62a04d37be3c0acbf29b9647d88c1d3b210d0037c157960e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 33 => 0x10385e7b182decc9569ace2614b8bdf8dc9977ee87bb771efa6e8bdccc45bed930f0f2ff6f024f4506268fe643ac1db08c082cabe1eeffb69bf0efa274751862dcda7185b64c49a356052f1c075ff32ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 34 => 0x100a90c8979d9480082314a32411667b25b600140eb22e761a6924b6c8680e9809c03a7da57b870c77a747fdf7022e7f0e9df91ec42ab3bc5290e9136b131a89af0c5690ad410afac1d77d4a93feec001095b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 35 => 0x10352c2269fe307ec0f7dc37757cb3272e267910e00d4833bb538b0a81cfa35d121990babdbf8d23b4a81c2620f19d0b414b8a3af27e6d152c3f532cb4ff6a6dbb232d2bc8c1198dc3130d4a37c145de6eb540834895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 36 => 0x10002ed647707043e5d12f6a0bbfd2ccf48adcd771abb4dc33bfac53fe7986ae7910c17128600420d4fb8f029e5db4040b6334e96e53821f49887999b90e4bbe58abb5c3fc44f0efc6feeb32df81e08b777cba421ec8dc434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 37 => 0x10387fbdcc6bb8e5377c243e12035b41fc19d296d903be0d983589886aa0a6ea4ebb225a08e1d3b445ad4771773ff09921d94508324058d37cc976503237d596f22e1b737390592a2d793e274eb72285694f87d53067fb0dd6a31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 38 => 0x100aa5d3377e752fec12e393e01c90438c4f09bdfd61e16b2dc6e6651d94c9109b9a9853b95ff97bff595d09a0bbce59e167b5ab0e56ffed06e5e4021bffc0112bb85a9e98711c0db7d53f222566951e54e4f9acb38f936b4e36a1df0ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 39 => 0x10351ecc90a083555310e8250c686fe34ae4f5f790415609f7c47fcd2033c0b679edd1efbf539a46b41fe11f05a348fb663258ce5f778562f5acbbb3d85862a76ddbc38fbed2c97c4fcf3d4726e7a30245faefc83f92202766ff2d9922f950230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 40 => 0x10001d3cc0a9c912532f1309000e7879ca5c4a034627a31eebeb0403d3235521a2f1e170dd91385874d4418fd8017056117207580953727293d24b0b422b66bab4bf76bddddb38253c1166fe9274da48c6e7aaf49f6b1261cc21c9b59ba2ed0761f438230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 41 => 0x10384f93fa1e8eff9bf609e1c8fe26b84b3f602e46d69e27c6eb0fe91467d52210baa2633fd3961d49861be5aa8da36b9c30ed296d9ee9204fa0842e3982b051b3c153bd31e02e08d5159119e7b052f870f612e48995391ab36782d79baeb7c30ca86d0a8d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 42 => 0x100a86f0e5b2da09e536eecf8deccfe52587df3e8fdecfeb779ac4aa6c4f92117f61d23474155f4238f522b449435459ec3a0b8a9fdb2db80e003dd13574b0e98ed85c1f217b2ed71c17af77504af0a61e7d45f22192bc00b3ef683ac8a1fb40eb3bc2942005ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 43 => 0x10353ea8971f24c2aa632399b27a8793100fa0365f692a0e856d95f86b97ddfd46ed07417b0edf1d398d4bc36ff8b7a3ae27f48b1a6efb8ded4b1bb681337550509143176a976dbc9e1875b48f8720697a0a0dfcd1b683e38273b50d135e1ec07e9bb5a96da97cfb1735ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 44 => 0x10003cf1236c8b15f434fef87f62ecd237ae2c83434ef58148ecd9bc670f1e6ba2391ee57a863539cec12c732f11f85a6c5e89ba1ebc4fe6fbddd625d0ece314c767244cc5d617eafc579cb11340c2c554990aa2fc3b27085b7408089efe416940e5190daa356b9850f1981f1735ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 45 => 0x103865aac7799af0ed1004fa35dc56d0b1b4864cbb29d1b988f5eef7d7d0ee578852a4b4f3210643d5c0e885e64b53525cc3ecfd5c9f6bd6dc831011ce142b81d202f8b9eb3f4a7bcf5db978de9dd8a5c46cad22ab02f121468680ece346cf7aa90027905f8ed2cd360031f0cf0ad81f1735ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | _ => 0

private def sample (t : Nat) := advance (t%16) (anchor (t/16))

private theorem forward (n t : Nat) : advance n (rows t)=rows (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change advance n (rows (t+1))=rows (t+(n+1))
    exact (ih (t+1)).trans (congrArg rows (by omega))

set_option maxRecDepth 16000 in
private theorem steps : ∀ k : Fin 45, advance 16 (anchor k.val)=anchor (k.val+1) := by decide +kernel

private theorem checked (k : Nat) (h : k≤45) : anchor k=rows (16*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      anchor (k+1) = advance 16 (anchor k) := (steps ⟨k,by omega⟩).symm
      _ = advance 16 (rows (16*k)) := congrArg (advance 16) (ih (by omega))
      _ = rows (16*k+16) := forward 16 (16*k)
      _ = rows (16*(k+1)) := congrArg rows (by omega)

private theorem correct (t : Nat) (h : t≤723) : sample t=rows t := by
  unfold sample
  rw [checked _ (by omega),forward]
  exact congrArg rows (by omega)

private def Good (i : Nat) (b : Bool) : Prop :=
  let A := age i b
  let J := index i b
  let l := badLength i
  let w := badWord i
  let j := whiteTick i
  l≤6 ∧ j<l ∧ w.testBit j=false ∧ A+9+l≤724 ∧ A≤J+470 ∧ J≤A+470 ∧
    (∀ k : Fin 15, k.val<9+l →
      (sample (A+k.val)).testBit (J+k.val)=(511+512*w).testBit k.val) ∧
    (sample (A+9+j)).testBit (J+10+j)=b

private instance (i : Nat) (b : Bool) : Decidable (Good i b) := by unfold Good; infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ (i : Fin 11) (b : Bool), Good i.val b := by decide +kernel

private theorem lookup : ∀ (l : Fin 7) (w : Fin 64), 0<l.val → w.val<2^l.val →
    w.val.testBit 0=false → w.val.testBit (l.val-1)=false →
    (∃ b : Fin 21, length b.val=l.val ∧ bits b.val=w.val) ∨
    ∃ i : Fin 11, badLength i.val=l.val ∧ badWord i.val=w.val := by decide +kernel

private theorem occurs (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (i : Nat) (hi : i<11) (b : Bool) :
    ∃ (A : Nat) (c : Int), A+9+badLength i≤724 ∧ -470≤c ∧ c≤470 ∧
      BurstAt s A c (badLength i) (badWord i) ∧ s (A+9+whiteTick i) (c+1)=b := by
  let A := age i b
  let J := index i b
  let c := (J : Int)-(A : Int)
  obtain ⟨len,jb,_,top,l,r,h,last⟩ := table ⟨i,hi⟩ b
  change badLength i≤6 at len
  change whiteTick i<badLength i at jb
  change A+9+badLength i≤724 at top
  change A≤J+470 at l
  change J≤A+470 at r
  have cell (t j : Nat) (small : t≤723) :
      (sample t).testBit j=s t ((j : Int)-(t : Int)) := by rw [correct t small,physical s start update]
  refine ⟨A,c,top,by dsimp [c]; omega,by dsimp [c]; omega,?_,?_⟩
  · intro k hk
    have v := h ⟨k,by omega⟩ hk
    change (sample (A+k)).testBit (J+k)=(511+512*badWord i).testBit k at v
    rw [cell _ _ (by omega),show ((J+k : Nat) : Int)-((A+k : Nat) : Int)=c by dsimp [c]; omega] at v
    exact v
  · change (sample (A+9+whiteTick i)).testBit (J+10+whiteTick i)=b at last
    rw [cell _ _ (by omega),
      show ((J+10+whiteTick i : Nat) : Int)-((A+9+whiteTick i : Nat) : Int)=c+1 by dsimp [c]; omega] at last
    exact last

/-- All 32 nonempty candidate white bursts starting and ending white are
classified on the singleton itself. Exactly the 21 listed words have
a fixed first-eastern color at every white position. -/
theorem exact_bursts (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (l w : Nat) (hl : 0<l) (cap : l≤6) (hw : w<2^l)
    (first : w.testBit 0=false) (last : w.testBit (l-1)=false) :
    (∀ j, j<l → w.testBit j=false → ∃ z, ∀ A c, A+9+l≤724 → -470≤c → c≤470 →
      BurstAt s A c l w → s (A+9+j) (c+1)=z) ↔
    ∃ b : Fin 21, length b.val=l ∧ bits b.val=w := by
  constructor
  · intro unique
    have maxWord : 2^l≤64 := Nat.pow_le_pow_right Nat.zero_lt_two cap
    rcases lookup ⟨l,by omega⟩ ⟨w,Nat.lt_of_lt_of_le hw maxWord⟩ hl hw first last with ok|bad
    · exact ok
    · obtain ⟨i,len,word⟩ := bad
      obtain ⟨_,jb,white,_,_,_,_,_⟩ := table i false
      change badLength i.val=l at len
      change badWord i.val=w at word
      rw [←len,←word] at unique
      obtain ⟨z,h⟩ := unique (whiteTick i.val) jb white
      have forced (b : Bool) : b=z := by
        obtain ⟨A,c,top,left,right,hist,e⟩ := occurs s start update i.val i.isLt b
        exact e.symm.trans (h A c top left right hist)
      exact False.elim ((by decide : false≠true) ((forced false).trans (forced true).symm))
  · rintro ⟨b,bl,bw⟩ j hj white
    subst l; subst w
    exact ⟨whiteValue b.val j,fun A c _ _ _ h => local_prediction s update A c b.val j b.isLt hj white h⟩

#print axioms exact_bursts
end W51.BlackBurstWitness
