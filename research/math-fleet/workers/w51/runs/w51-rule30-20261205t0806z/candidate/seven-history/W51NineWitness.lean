import W51SevenCatalogue
import W51EasternSynchronization

/-! An exact singleton classification of nine-readout words determining
both subsequent eastern cells, with physical witnesses to all failures. -/

namespace W51.NineWitness

open W51.SevenHistory W51.SevenCatalogue W51.EasternSynchronization

private def entries : Nat := 0x8863f8863f51c7986439462388602b480338681dcc84985e2a8763b060378701f44212c78218661c85c294502385c3c05e17c261a02616084488601b88c2f040110883e86e1e0ac39c7c31076208641b04e22c6a204c4478722e41a15c1a1143414c1c0602419c24158723908a3740c0980c050684e83a10848214461685615c3e10c863d8180ac784c86c2d83c3243c2a43e2f838134741f81e148563044c24c4c210681f844360582b88e2e0521946c538702d06e298802285618018100b63b8582d82e2301a0582c160280c422180221483c1b44a1502e258040348a338320e00a0880a04c78258380f85c19024078621e04415846200361b8882d01407046388140403c25840150200c816098842d0201086a2c0722583a3103a29846110341008e2c83612098384782f0721e86019064208221289055072218542f0622d4763287e244661e02c194822e87023c443241e0dcc0450581c40a0600a0283011c1a0786e2c43e204a4348200ac6c2847e2144a3485417c16134160f0c4424781e84619454164581dc301281e0e418040160e4260b82a15c4e1403a1642013c4024442238120f0120bc3a224220842c1c80202844314702247e278300d8742907e20c08074080385017c3016c200981008068238360ec60224381785a18c120242e26c2e1e8601dc42148441fc020184c38c52218862cc1206850294280d8543c478384962d81203c401683e14c2a1484e138681b414088402941e0b46e36c1e0fcc2448822c46e42c70248682bc7e25c66414622e05e27c0404c320f42a0f8341940400c502a4300cc721c43411c381e4521acba4389c4342617c180bc601c45e1881a12c1405c621f4201189c41c8e29c70204441e4682a84213c602c812015acc50642d87c23074210641d42a188a03509031038168200843a270100b8ce4f01c0c8423905429048384561b0aa3783e0f82c0e008050361040801c18090180604417c241203c294381246c2b03c1f074258301b81e0900e0803e2583617846300221001a1481a10ca8350260ac822203014864240140e03228832208402e0761d84418052158703d0b23980806008028761e0561c02a19818078683c016030ba4fc5c394140d0240a84c310421103e1f8281403417c381501e1282a0c8b24003e2300c08c0c0484221c46138100ec100a06e3d86a3bc843402007caa47800014542402a1b8341f0281606e2181c050462f8521c0382582e0c87228c7c1fc5a2d03020c220e8220c4302200602c902e01607c261d84e16884374742301e0880e0703e2e8340dc301d8241405a3a85a2b48228036160982c85817c4a19010010b43d848158a06b04e1a85e1c040130241b83e1688a350000003219c2a0a834230260f0502084c1482410010050d04887643040258180e0260c8160b8523b066328462c0582286a530562d0562b810020403286a3083c1301e0c85a1c0140b01e0a80c028501a012074661a8020001c0a8020449e2f8602e870260441982a1301c0e0b464812058c4560c0434924106e238423204a144582503c168b44307c2489649070218904a08e47924860020345c2602a16886460280e0300e81a0680a0900a0586820022078744807a2d83a2c02e0b8642603210972990300bc742d020128683e0361d0d051c6a1b08232442298241a0160a4462a06e1c8aa6201c140ae5584e23036138181183a2a012048321401e10492640341b89a4008c28092318942a84a2b054158762104621076318401287e330461792e9b0661d0843f41000c663ac663a192b4c6a1e4ca4ac963247a22c4413c5224060184281b02817c8e3084a188d85cc963fca83946c21c361541e0749a4a88c3840e0ec0e06552a9c581647849c1a0b44030c3a1444e25c20150982d85a2cc68450541a0702ac8223c302483c0ec2e1782a0d44c16c060442811c340f4501c00600c641f0381c01608c1605c42168220dc862e02211c481203611ca43b8902d06621c2413c843607422c2e2282e1a44633c200e40c0780c03c321241c0845238c220bc682643416c481a456174442fc200fc18138180fc642203c170140cc240948237c722308021c2e1343e22c52184220ac1209c3a1841403c82554301fc902b404024882cc522a46c4dc340c42c15c50148a231c422aca25248a251026b46e3c860284060542c10c0601c68284320d43a1fc541bc281841a0cc7427416064902ac461f47231c0c000662e8762209232c641a0120cc220905e3b84e248ac38c401003811c2e0f8682141a0a03e2a43a13c100d81009c381882411c1c118280b484230561a83429c34218b03fc723ec0a0700a03c1a08008000bc508402a840200441283618c2c0d00e0940e054e85a8c6474683a0621806438ca03402a17c1e06c903503a26032298322105223c240dc281a818084ae51c944a4321ec2615c5c2c8761fc6c2080a008501bc4a168261cc40178822142c0bc4e158281007240c261107a1ec180cc482d05a230582cc2e1fc6c310200d8200bc0e038462dc040102e21c040587e29c2c1487656c1406c443384c150241c83e178823607222c984382c178683fc1c070240880c06c3c2d880230b63c8320c02e1c82213c442a46c1cc58398582ac502481e15c721d838148581ac341589432c962bc78228561687832048188681ec0e00194b546c1fcb23c4461445c2bc2a1c46a36c4c1941e17c1e13c9c4b41007e653745a17c923c43c154d653c5c2d48424c321d046274301885e240280984a420582483222c240ec922e44a138682242614c6e3e4220f44a1ac0e04c54394240ccae5a4581846a2683e18416118160dcdc81482294140ac16044922cc0603c8a2d4360d44421c2e1647238c8c2646243c6229c542c4340ec641e42a1dc922b40e01c78234661b0603cc3e3183a124301043c14c1c0b4120ec120a05a248581bc362a4362241c0980a014b444c422b42e0ec1006492420641982c184400fc3422400034260ec1a09cb0524342745e2dc0c01c281d44c17c8422450160442741a0d44a2e05c24c180d4100416a9742c11c802a474284c255c40180e676c2e1806619c3c124cc4fc481344031c6e1d45225c201605624c3a15c963347a234cc52c5e3947e34c6e2046c37c5e2c42014c120845227c5c18c342640002c602586a1ac8a3005a25c8838428154322cc322445a19c260dc763841812c604e41805c380e40804c462243017c7c4c4360f4661fc2006ce85d4681c46c23c321105c25c140f4382bc2c0a46225c300f4503bc4210c362b43623c362840e02c4e184521785e25c1e11c2e1241a0ec7629442190681a43e13cc65a4701ec542645c1c49834c502e0825146e38c22154140946226c6c1b48a3904429c583b45c1ac5a1641a13c902843a0fcc24744c22c6e244341285e2641610c764c44c29c382441003c60264541843013c1c0f46e31c40140906345e1dc5c364601acac3f48a27caa414543449229c3c1046c1ec401cca83845214c4a2a44420c58284421592c994621bd8cb243e11c883f4aa3945a29c4416c60384641cc4e2c45c2ad1a794803d4823e01200
private def entry (w : Nat) (b : Bool) := (entries >>> (20*(2*w+b.toNat))) % 2^20
private def age (w : Nat) (b : Bool) := entry w b % 512
private def index (w : Nat) (b : Bool) := (entry w b / 512) % 512
private def color (w : Nat) (b : Bool) := entry w b / 262144

def History (s : Nat → Int → Bool) (n w A : Nat) (c : Int) : Prop :=
  ∀ k, k<n → s (A+k) c=w.testBit k

def readPair (s : Nat → Int → Bool) (t : Nat) (c : Int) : Nat :=
  (s t (c+1)).toNat+2*(s t (c+2)).toNat

private def Good (w : Nat) (b : Bool) : Prop :=
  let a := age w b
  let j := index w b
  a+9≤320 ∧ a≤j+32 ∧ j≤a+32 ∧
    (∀ k : Fin 9, (sample (a+k.val)).testBit (j+k.val)=w.testBit k.val) ∧
    ((sample (a+9)).testBit (j+10)).toNat+2*((sample (a+9)).testBit (j+11)).toNat=color w b

private instance (w : Nat) (b : Bool) : Decidable (Good w b) := by unfold Good; infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 28000000 in
private theorem table : ∀ (w : Fin 512) (b : Bool), Good w.val b := by decide +kernel

set_option maxRecDepth 12000 in
private theorem separates : ∀ w : Fin 512, color w.val false=color w.val true → w.val=255 ∨ w.val=511 :=
  by decide +kernel

private theorem witness (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (w : Nat) (hw : w<512) (b : Bool) : ∃ (A : Nat) (c : Int), A+9≤320 ∧ -32≤c ∧ c≤32 ∧
      History s 9 w A c ∧ readPair s (A+9) c=color w b := by
  let A := age w b
  let J := index w b
  let c := (J : Int)-(A : Int)
  obtain ⟨hi,l,r,h,last⟩ := table ⟨w,hw⟩ b
  change A+9≤320 at hi
  change A≤J+32 at l
  change J≤A+32 at r
  have read (a j : Nat) (bound : a≤580) := sample_bit s start update a j bound
  refine ⟨A,c,hi,by dsimp [c]; omega,by dsimp [c]; omega,?_,?_⟩
  · intro k hk
    have cell := h ⟨k,hk⟩
    change (sample (A+k)).testBit (J+k)=w.testBit k at cell
    rw [read _ _ (by omega),show ((J+k : Nat) : Int)-((A+k : Nat) : Int)=c by dsimp [c]; omega] at cell
    exact cell
  · change ((sample (A+9)).testBit (J+10)).toNat+2*((sample (A+9)).testBit (J+11)).toNat=color w b at last
    rw [read _ _ (by omega),read _ _ (by omega),
      show ((J+10 : Nat) : Int)-((A+9 : Nat) : Int)=c+1 by dsimp [c]; omega,
      show ((J+11 : Nat) : Int)-((A+9 : Nat) : Int)=c+2 by dsimp [c]; omega] at last
    exact last

/-- Only the two eight-black-prefix histories force the eastern pair.
Every other history has two distinct continuations inside a finite
rectangle of the singleton spacetime. -/
theorem exactly_nine (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (w : Nat) (hw : w<512) :
    (∃ z, ∀ (A : Nat) (c : Int), A+9≤320 → -32≤c → c≤32 → History s 9 w A c →
      readPair s (A+9) c=z) ↔ w=255 ∨ w=511 := by
  constructor
  · rintro ⟨z,h⟩
    have same (b : Bool) : color w b=z := by
      obtain ⟨A,c,hi,l,r,hist,cell⟩ := witness s start update w hw b
      exact cell.symm.trans (h A c hi l r hist)
    exact separates ⟨w,hw⟩ ((same false).trans (same true).symm)
  · rintro (rfl|rfl)
    · refine ⟨3,fun A c _ _ _ h => ?_⟩
      obtain ⟨a,b⟩ := nine s update A c false h
      simp [readPair,a,b,Bool.toNat]
    · refine ⟨2,fun A c _ _ _ h => ?_⟩
      obtain ⟨a,b⟩ := nine s update A c true h
      simp [readPair,a,b,Bool.toNat]

private def extend (n w : Nat) := w <<< (9-n)
private theorem powers : ∀ n : Fin 9, 2^n.val≤256 := by decide +kernel

set_option maxHeartbeats 16000000 in
private theorem suffix : ∀ (n : Fin 9) (w : Fin 256), w.val<2^n.val →
    extend n.val w.val<512 ∧ extend n.val w.val≠255 ∧ extend n.val w.val≠511 ∧
    ∀ j : Fin 8, j.val<n.val → (extend n.val w.val).testBit (9-n.val+j.val)=w.val.testBit j.val := by
  decide +kernel

/-- For every shorter word, two different subsequent pairs actually occur
by the same deadline and within the same 65 physical columns. -/
theorem no_shorter (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (n w : Nat) (hn : n<9) (hw : w<2^n) :
    ∃ (A B : Nat) (c d : Int), A+n≤320 ∧ B+n≤320 ∧ -32≤c ∧ c≤32 ∧ -32≤d ∧ d≤32 ∧
      History s n w A c ∧ History s n w B d ∧ readPair s (A+n) c≠readPair s (B+n) d := by
  have sw := Nat.lt_of_lt_of_le hw (powers ⟨n,hn⟩)
  let v := extend n w
  obtain ⟨bound,n0,n1,bits⟩ := suffix ⟨n,hn⟩ ⟨w,sw⟩ hw
  have shift (a : Nat) (c : Int) (h : History s 9 v a c) : History s n w (a+(9-n)) c := by
    intro j hj
    have read := h (9-n+j) (by omega)
    rw [show a+(9-n)+j=a+(9-n+j) by omega]
    exact read.trans (bits ⟨j,by omega⟩ hj)
  obtain ⟨a,c,hi,l,r,h,x⟩ := witness s start update v bound false
  obtain ⟨b,d,hi',l',r',h',y⟩ := witness s start update v bound true
  have distinct : color v false≠color v true := fun e => (separates ⟨v,bound⟩ e).elim n0 n1
  refine ⟨a+(9-n),b+(9-n),c,d,by omega,by omega,l,r,l',r',shift a c h,shift b d h',?_⟩
  rw [show a+(9-n)+n=a+9 by omega,show b+(9-n)+n=b+9 by omega,x,y]
  exact distinct

#print axioms History
#print axioms readPair
#print axioms exactly_nine
#print axioms no_shorter
end W51.NineWitness
