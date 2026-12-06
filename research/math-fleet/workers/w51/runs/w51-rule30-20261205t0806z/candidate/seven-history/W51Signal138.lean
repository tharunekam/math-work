import W51StripSignal

namespace W51.Signal138
open W51.StripSignal

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blocks : Blocks :=
  ⟨26,552,138,414,0x3fdfefffffbfffffbfffffffffffffffffe,27712097,
    (fun b => if b then 0x1a6da61e38a3813cf5cfdcb2a72674359d39bc611ce2781cb3d97e0c261930bd816df4a018a475fe0879a480f963b7e9682290e8fdd6f3726689c43856107cfabef90951321f6aec3e4548bc87a8f4b79509b44eaf62bb352834c29d7c703669040238efbfdcf3224a72c3db043026207c0383f9002024effdfbb324a422c3b5a3d022a3cafdd5cb5266a0c6d855f0517a89fae950e4d36af3b1c54422e7a87dd39504a6ceafb58b3522a0c283d5f037caa4022755bfc39aa2482155db3deaa62ca555830daaa02f1555f89eaaa40e5555bf3aaaa12cd5559d0aaaa66f5555852aaaa06d5553f8aaaa24f55543b2aaabcc35552702aaa39fd555ce4aaa8b3b5550c22aaa703d5559fcaaaa12755501d9aaafe61554485eaabb7a5554c4daaa70715559f9eaa8e4e55533b3aaac22cd5503d0aa9fcaf5564b52aa5b46d5462b8aa85d4f557a6b2aa238c354dcf02ab109fd541f64aabe45b5425ba2a83a23d5023dcaafdca7544a759a8759a1579a15ea4e3ea5473c8da84277157bd99ea2261655dd81869117e051ee93fa1336c941c28b681037457efc47a9327b94ec394e88bceb30f4b342f2b42bd2d47d4831b91b7c14ee24beb33c748c2c84770308799fc004e127ffb3ed924c25168703ae8f9fcd364e4b1c7b3b4104c22bef703d4884026b747fd8c40491707076e9f8045364ffbac5b494d06276b1f824541203babedfa2348a43dc775a26799a3d84e15a6073ea38042542007da83ff9157c921ea4b6de55b4513a8c7aecd304d30ac071c0d004100affbeff324c892c3b0f6cbcc0988cb00e0b0c0080c0bff7f00c9291ff0ed692408a8edbf75731499a9c1b61510145eaefeba548934da8f6c715728b9ea9d74e54e69b3a88562cd0fa830a0957c0c0ea900bf356ff242a892dbd576d14aa9881b5560fe2aa8093d557e1caaa93e75556a59aaa83a15556cdeaaab0a555540daaaabf15554c9eaaab0e55551f3aaaa12cd555ed0aaa88af5557752aaa446d5547b8aaab94f55516b2aaa68c35558f02aaa09fd555f64aaa645b5545ba2aaba23d5523dcaaa3ca7555cb59aa90c61556f05eaa89fa5540e4daa80871557f79eaa244e5543bb3aa8222cd503dd0aa0266f55fd852aa4a06d53b5f8aacc64f550b872a80cf9d53f0966ac9f68550e457a9f3ba95642236a5bddc5462667a85d8595066061af85f81497a4fe8e95b25736a2da428dd15bd711ea269ee5038e53afcf3acd272cd0ad9d0af0a11f520dee46c0a53b880daccf00a30b2ff5c0c32467f003b849ffccfb644b0945a740eba047f34dfb92c714ced041b08afbcc0f5227009add9ff63101245c1c1dba7e0114d93feeb16d2534189dac7e09150480eeafb7e88d2290f71dd6899e668f613856981cfa8e010950801f6a0ffe455f2487a92db7956d144ea31ebb34c134c2b01c7034010402bfefbfcc93224b0ec3db2f3026232c0382c30020302ffdfc0324a47fc3b5a49022a3b6fdd5cc5266a706d85440517abbfae95224d36a3db1c55ca2e7aa75d39539a6cea2158b343ea0c28255f037daa4029155bfceeaa24b3355db1c2aa62e7d558284aaa00fb555ff22aaa443d555bbcaaaa2275555dd9aaaa661555485eaaab7a555544daaaa0715555f9eaaaa4e55553b3aaaa22cd5543d0aaabcaf5554b52aaab46d554c78aaab04f5554072aaa7f9d5544966aa87685550457aaafba95552236aa83dc5557ca7aaa4b595547461aa99b8155614feaa81b25557e2daa8483155077c1aa7990155961feaa1812553e01daac801154b7feeab4493351bb6c2ae228bd53dd74a9ca69b510d8e2a1f173d412e9ca9ed3675651c59a86e7a1405395e806cea500508da006f71400529ebffad65124d1861db1e0411413fbeebec913348b61c2b7441034479efc7b9652794e86d96b2f8a18c320de0bc3f13f4bc9ec9a27650e03986f3821789c03e97660256987fda8e0491573f76ea9c9988d674e0f1840809e07f7f65f8449864fbb605b2228062ddd7f826669203858edfcfa08a4b23f75a2dc99a0310e15bc1f3eacbe42550c87da9f0f91512f21ea1d2de55e6d13aa58aecd5a0d30a15f1c0c1a4100be3beff13cc8921cb0f6c10c09881f00e0fe4008093bff7e1cc9293e70ed6c8408a877bf75799499a961b61518145ea17eba55e934daa56c7155a8b9ea1574e55ea9b3aa5562cd5aa830a1557c0deaa900a5556ff5aaa892155576deaaa98a555560baaaa80cd5557f0aaaa91f5555692aaaa8ed555568aaaaa8f5555572aaaaa9d55554e6aaaa88555550faaaaa0955555f6aaaaa45555507aaaaaf9555544eaaaa8735555042aaaa7bd555594aaaaa1b55555e2aaaa13d55541caaaabe75555259aaaa3a15554cdeaaab0a555540daaaa7f1555449eaaa87655557986aaa4e0555473faaab9c95551676aaa1845555e07aaaa5f9555064eaaaf8735544f9c6a8721055043efaa07c895404b76abfb445524c7baa3b04cd422fb0a83d22f57cadd2a4b511d5b46ee6a2b8885034f77afc729944b9d61874e68104738fe079cf2404e72d80739d1004211effbdee4494a53876b5ac845463007ab82e04d4fd3fb1b26a4c1438db01bcea2fe2735d25d99a6da61 else 0x1a6da61e38a3813cf5cfdcb2a72674359d39bc611ce2781cb3d97e0c261930bd816df4a018a475fe0879a480f963b7e9682290e8fdd6f3726689c43856107cfabef90951321f6aec3e4548bc87a8f4b79509b44eaf62bb352834c29d7c703669040238efbfdcf3224a72c3db043026207c0383f9002024effdfbb324a422c3b5a3d022a3cafdd5cb5266a0c6d855f0517a89fae950e4d36af3b1c54422e7a87dd39504a6ceafb58b3522a0c283d5f037caa4022755bfc39aa2482155db3deaa62ca555830daaa02f1555f89eaaa40e5555bf3aaaa12cd555ed0aaaa8af5555752aaa846d5557b8aaaa94f5554eb2aaa88c35550f02aaa09fd555f64aaaa45b5553ba2aaa223d5543dcaaabca75552759aaa39a1554215eaa83ea5557c8daaa2771555d99eaaa61655538186aacfe0555093faaaf6c955328b6aa4374555bc47aaa27b9550394eaafceb3544b342a8742bd5047d4aa0791b5404ee2abfb33d524c2caa3b030d422fc0a83d27f57cad92a4b516d4746e8a84788f57b9772a22199d43de166bca5e8510da57a6f15a9589ea36a0e55c53f3aa7a2423595dbdc61a62678138384fecfcfb2472722db9d9dd14e6111eb381ee42cfe53bd093aca6f6cd0d898b1e60e0c138080bea00ff48dff2476649db9b87662117985de1960665e180584817fa00fe923f0936dc9f6c510c98baef760cd32980b1c2e00c1033ff01fac92fe430ed25a2f31da3d2c11591d01eaee6fe5533893aac20ecd0bdf30af4a42f4475bd2879a26d7963d8a218260cde0380b13fcff41c90927e76f6d9398988ece0e0f3080802c0ff7e3009293c00ed690008a81fff75612499a9edb61565145ea86eba540534da806c7157f8b9ea4974e54769b3a84562cd07a830af957c0c4ea90087356ff042a8927bd576d94aa98a1b5560de2aa8013d557e1caaa93e75556a59aaa83a15556cdeaaab0a555540daaaabf15554c9eaaab0e55551f3aaaa12cd555ed0aaa88af5557752aaa446d5547b8aaab94f55516b2aaa68c35558f02aaa09fd555f64aaa645b5545ba2aaba23d5523dcaaa3ca7555cb59aa90c61556f05eaa89fa5540e4daa80871557f79eaa244e5543bb3aa8222cd503dd0aa0266f55fd852aa4a06d53b5f8aacc64f550b872a80cf9d53f0966ac9f68550e457a9f3ba95642236a5bddc5462667a85d8595066061af85f81497a4fe8e95b25736a2da428dd15bd711ea269ee5038e53afcf3acd272cd0ad9d0af0a11f520dee46c0a53b880daccf00a30b2ff5c0c32467f003b849ffccfb644b0945a740eba047f34dfb92c714ced041b08afbcc0f5227009add9ff63101245c1c1dba7e0114d93feeb16d2534189dac7e09150480eeafb7e88d2290f71dd6899e668f613856981cfa8e010950801f6a0ffe455f2487a92db7956d144ea31ebb34c134c2b01c7034010402bfefbfcc93224b0ec3db2f3026232c0382c30020302ffdfc0324a47fc3b5a49022a3b6fdd5cc5266a706d85440517abbfae95224d36a3db1c55ca2e7aa75d39539a6cea2158b343ea0c28255f037daa4029155bfceeaa24b3355db1c2aa62e7d558284aaa00fb555ff22aaa443d555bbcaaaa2275555dd9aaaa661555485eaaab7a555544daaaa0715555f9eaaaa4e55553b3aaaa22cd5543d0aaabcaf5554b52aaab46d554c78aaab04f5554072aaa7f9d5544966aa87685550457aaafba95552236aa83dc5557ca7aaa4b595547461aa99b8155614feaa81b25557e2daa8483155077c1aa7990155961feaa1812553e01daac801154b7feeab4493351bb6c2ae228bd53dd74a9ca69b510d8e2a1f173d412e9ca9ed3675651c59a86e7a1405395e806cea500508da006f71400529ebffad65124d1861db1e0411413fbeebec913348b61c2b7441034479efc7b9652794e86d96b2f8a18c320de0bc3f13f4bc9ec9a27650e03986f3821789c03e97660256987fda8e0491573f76ea9c9988d674e0f1840809e07f7f65f8449864fbb605b2228062ddd7f826669203858edfcfa08a4b23f75a2dc99a0310e15bc1f3eacbe42550c87da9f0f91512f21ea1d2de55e6d13aa58aecd5a0d30a15f1c0c1a4100be3beff13cc8921cb0f6c10c09881f00e0fe4008093bff7e1cc9293e70ed6c8408a877bf75799499a961b61518145ea17eba55e934daa56c7155a8b9ea1574e55ea9b3aa5562cd5aa830a1557c0deaa900a5556ff5aaa892155576deaaa98a555560baaaa80cd5557f0aaaa91f5555692aaaa8ed555568aaaaa8f5555572aaaaa9d55554e6aaaa88555550faaaaa0955555f6aaaaa45555507aaaaaf9555544eaaaa8735555042aaaa7bd555594aaaaa1b55555e2aaaa13d55541caaaabe75555259aaaa3a15554cdeaaab0a555540daaaa7f1555449eaaa87655557986aaa4e0555473faaab9c95551676aaa1845555e07aaaa5f9555064eaaaf8735544f9c6a8721055043efaa07c895404b76abfb445524c7baa3b04cd422fb0a83d22f57cadd2a4b511d5b46ee6a2b8885034f77afc729944b9d61874e68104738fe079cf2404e72d80739d1004211effbdee4494a53876b5ac845463007ab82e04d4fd3fb1b26a4c1438db01bcea2fe2735d25d99a6da61),
    (fun b => if b then 0xa10500900a4291080294300c44080020140000030100000244121800480300011020240000c04000010048000222810241120402445009040088800014884011400140401 else 0xa10500900a429102000080940009804445220114c292404884121800480300011020240000c04000010048000222810241120402445009040088800014884011400140401)⟩

private def step (b : Bool) (j : Nat) : Prop :=
  value blocks b (j+1)=W51.WideStrip.next blocks.n (color blocks j)
    ((blocks.exterior b).testBit j) (value blocks b j)

private instance (b : Bool) (j : Nat) : Decidable (step b j) := by
  unfold step
  infer_instance

private theorem table_false_0_34 : ∀ i : Fin 34, step false (0+i.val) :=
  by decide +kernel

private theorem table_false_34_35 : ∀ i : Fin 35, step false (34+i.val) :=
  by decide +kernel

private theorem table_false_0_69 : ∀ i : Fin 69, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_34 table_false_34_35

private theorem table_false_69_34 : ∀ i : Fin 34, step false (69+i.val) :=
  by decide +kernel

private theorem table_false_103_35 : ∀ i : Fin 35, step false (103+i.val) :=
  by decide +kernel

private theorem table_false_69_69 : ∀ i : Fin 69, step false (69+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_69_34 table_false_103_35

private theorem table_false_0_138 : ∀ i : Fin 138, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_69 table_false_69_69

private theorem table_false_138_34 : ∀ i : Fin 34, step false (138+i.val) :=
  by decide +kernel

private theorem table_false_172_35 : ∀ i : Fin 35, step false (172+i.val) :=
  by decide +kernel

private theorem table_false_138_69 : ∀ i : Fin 69, step false (138+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_138_34 table_false_172_35

private theorem table_false_207_34 : ∀ i : Fin 34, step false (207+i.val) :=
  by decide +kernel

private theorem table_false_241_35 : ∀ i : Fin 35, step false (241+i.val) :=
  by decide +kernel

private theorem table_false_207_69 : ∀ i : Fin 69, step false (207+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_207_34 table_false_241_35

private theorem table_false_138_138 : ∀ i : Fin 138, step false (138+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_138_69 table_false_207_69

private theorem table_false_0_276 : ∀ i : Fin 276, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_138 table_false_138_138

private theorem table_false_276_34 : ∀ i : Fin 34, step false (276+i.val) :=
  by decide +kernel

private theorem table_false_310_35 : ∀ i : Fin 35, step false (310+i.val) :=
  by decide +kernel

private theorem table_false_276_69 : ∀ i : Fin 69, step false (276+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_276_34 table_false_310_35

private theorem table_false_345_34 : ∀ i : Fin 34, step false (345+i.val) :=
  by decide +kernel

private theorem table_false_379_35 : ∀ i : Fin 35, step false (379+i.val) :=
  by decide +kernel

private theorem table_false_345_69 : ∀ i : Fin 69, step false (345+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_345_34 table_false_379_35

private theorem table_false_276_138 : ∀ i : Fin 138, step false (276+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_276_69 table_false_345_69

private theorem table_false_414_34 : ∀ i : Fin 34, step false (414+i.val) :=
  by decide +kernel

private theorem table_false_448_35 : ∀ i : Fin 35, step false (448+i.val) :=
  by decide +kernel

private theorem table_false_414_69 : ∀ i : Fin 69, step false (414+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_414_34 table_false_448_35

private theorem table_false_483_34 : ∀ i : Fin 34, step false (483+i.val) :=
  by decide +kernel

private theorem table_false_517_35 : ∀ i : Fin 35, step false (517+i.val) :=
  by decide +kernel

private theorem table_false_483_69 : ∀ i : Fin 69, step false (483+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_483_34 table_false_517_35

private theorem table_false_414_138 : ∀ i : Fin 138, step false (414+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_414_69 table_false_483_69

private theorem table_false_276_276 : ∀ i : Fin 276, step false (276+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_276_138 table_false_414_138

private theorem table_false_0_552 : ∀ i : Fin 552, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_276 table_false_276_276

private theorem table_true_0_34 : ∀ i : Fin 34, step true (0+i.val) :=
  by decide +kernel

private theorem table_true_34_35 : ∀ i : Fin 35, step true (34+i.val) :=
  by decide +kernel

private theorem table_true_0_69 : ∀ i : Fin 69, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_34 table_true_34_35

private theorem table_true_69_34 : ∀ i : Fin 34, step true (69+i.val) :=
  by decide +kernel

private theorem table_true_103_35 : ∀ i : Fin 35, step true (103+i.val) :=
  by decide +kernel

private theorem table_true_69_69 : ∀ i : Fin 69, step true (69+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_69_34 table_true_103_35

private theorem table_true_0_138 : ∀ i : Fin 138, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_69 table_true_69_69

private theorem table_true_138_34 : ∀ i : Fin 34, step true (138+i.val) :=
  by decide +kernel

private theorem table_true_172_35 : ∀ i : Fin 35, step true (172+i.val) :=
  by decide +kernel

private theorem table_true_138_69 : ∀ i : Fin 69, step true (138+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_138_34 table_true_172_35

private theorem table_true_207_34 : ∀ i : Fin 34, step true (207+i.val) :=
  by decide +kernel

private theorem table_true_241_35 : ∀ i : Fin 35, step true (241+i.val) :=
  by decide +kernel

private theorem table_true_207_69 : ∀ i : Fin 69, step true (207+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_207_34 table_true_241_35

private theorem table_true_138_138 : ∀ i : Fin 138, step true (138+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_138_69 table_true_207_69

private theorem table_true_0_276 : ∀ i : Fin 276, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_138 table_true_138_138

private theorem table_true_276_34 : ∀ i : Fin 34, step true (276+i.val) :=
  by decide +kernel

private theorem table_true_310_35 : ∀ i : Fin 35, step true (310+i.val) :=
  by decide +kernel

private theorem table_true_276_69 : ∀ i : Fin 69, step true (276+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_276_34 table_true_310_35

private theorem table_true_345_34 : ∀ i : Fin 34, step true (345+i.val) :=
  by decide +kernel

private theorem table_true_379_35 : ∀ i : Fin 35, step true (379+i.val) :=
  by decide +kernel

private theorem table_true_345_69 : ∀ i : Fin 69, step true (345+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_345_34 table_true_379_35

private theorem table_true_276_138 : ∀ i : Fin 138, step true (276+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_276_69 table_true_345_69

private theorem table_true_414_34 : ∀ i : Fin 34, step true (414+i.val) :=
  by decide +kernel

private theorem table_true_448_35 : ∀ i : Fin 35, step true (448+i.val) :=
  by decide +kernel

private theorem table_true_414_69 : ∀ i : Fin 69, step true (414+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_414_34 table_true_448_35

private theorem table_true_483_34 : ∀ i : Fin 34, step true (483+i.val) :=
  by decide +kernel

private theorem table_true_517_35 : ∀ i : Fin 35, step true (517+i.val) :=
  by decide +kernel

private theorem table_true_483_69 : ∀ i : Fin 69, step true (483+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_483_34 table_true_517_35

private theorem table_true_414_138 : ∀ i : Fin 138, step true (414+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_414_69 table_true_483_69

private theorem table_true_276_276 : ∀ i : Fin 276, step true (276+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_276_138 table_true_414_138

private theorem table_true_0_552 : ∀ i : Fin 552, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_276 table_true_276_276

theorem checked : Checked blocks := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
  · intro b; cases b <;> decide +kernel
  · intro b; cases b <;> decide +kernel
  · intro b j
    change step b j.val
    have fit : j.val<552 := by simpa only [blocks] using j.isLt
    cases b with
    | false => simpa only [Nat.zero_add] using (table_false_0_552 ⟨j.val,fit⟩)
    | true => simpa only [Nat.zero_add] using (table_true_0_552 ⟨j.val,fit⟩)
  · intro b; cases b <;> decide +kernel

theorem aperiodic : ¬EventuallyPeriodic (masked blocks powers) :=
  preserves_aperiodicity blocks checked powers powers_aperiodic

theorem blocked : ∀ b, Blocked blocks b (if b then 0 else 0) := by
  intro b; cases b <;> decide +kernel

#print axioms checked
#print axioms aperiodic
#print axioms blocked
end W51.Signal138
