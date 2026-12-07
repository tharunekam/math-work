import FixedSound
import RankCutoffs

namespace A257926Finite.Legendre.SmallPhi

private def page (i : ℕ) : ℕ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        0xd8370e03a0d8370e03a0d4360dc390d4360dc380d0350d8370cc340d4360c8330d0350c4320cc340c0310c8330bc300c4320b82f0c0310b42e0bc300b42e0bc300b02d0b82f0ac2c0b42e0a82b0b02d0a42a0ac2c0a0290a82b09c280a42a09c280a42a098270a0290942609c28090250982708c240942608823090250842208c24080210882307c200842207c20084220781f080210741e07c200701d0781f06c1c0741e0681b0701d0641a06c1c060190681b05c180641a05817060190541605c18050150581704c140541604813050150441204c14040110481303c10044120380f040110340e03c100300d0380f02c0c0340e0280b0300d0240a02c0c020090280b01c080240a01807020090140601c08010050180700c040140600803010050040200c0400401008030040100402004010040100401004010000000000
      else
        if i < 2 then
          0x19c691b87419c691b874198681b473194671b072190661ac7118c651a87018c651a46f188641a06e1846319c6d180621986c17c611946b178601906a178601906a1745f18c691745f188681705e1846716c5d1806616c5d1806616c5c17c6516c5c17c641685b178631645a17462160591706115c5816c60158571685f158571685e154561645d150551605c150551605c14c5415c5b148531585a1445215459140511505813c5014c571384f148561344e144551304d140541304d13c5312c4c138521284b134511244a130501204912c4f11c481284e11c481284e118471244d114461204c114461204b1104511c4a10c44118491084311448108431144810442110471004110c4610041108450fc40104440f83f100430f43e0fc420f03d0f8410ec3c0f4400e83b0f03f0e83b0f03e0e43a0ec3d0e0390e83c0dc380e43b
        else
          0x25c9c294b02589b290af2549a28cae25099288ad25099288ac24c98284ab24c98280aa2489727ca924496278a824095274a723c94270a623c94270a62389326ca523492268a423091264a322c90260a222c8f25ca12288e258a02248d2549f2208c2509e21c8b24c9d2188a2489c214892449b214892409a2108823c9920c872389820c87238972088623496208862349620485230952048522c9420084228931fc83224921fc83224921f882220911f48121c901f0802188f1ec7f2148e1e87e2108d1e47d20c8c1e47d20c8b1e07c2088a1dc7b204891dc7a200881d8791fc871d8791f8861d4781f4851d4781f4841d0771f0831d0771f0831cc761ec821c8751e8811c4741e4801c4731e07f1c0721dc7e1bc711d87d1b8701d47c1b46f1d07b1b06e1cc7a1ac6d1c8791a86c1c4781a86c1c4771a46b1c0761a06a1bc75
    else
      if i < 5 then
        if i < 4 then
          0x31cd0370eb318cf36cea314ce368e9314cd364e8310cc360e730ccb35ce630ccb35ce5308ca358e4304c9354e3300c8350e22fcc734ce12f8c6348e02f4c5344df2f0c4340de2f0c433cdd2f0c433cdd2ecc3338dc2e8c2334db2e4c1330da2e4c1330d92e0c032cd82dcbf328d72dcbf324d62d8be320d52d4bd31cd42d0bc318d32ccbb314d22c8ba310d12c4b930cd02c0b8308cf2c0b7304ce2c0b7304ce2bcb6300cd2b8b52fccc2b4b42f8cb2b0b32f4ca2acb22f0c92a8b12ecc82a4b02e8c72a4b02e8c62a0af2e4c529cae2e0c429cae2e0c4298ad2dcc3294ac2d8c2290ab2d4c128caa2d0c028caa2ccbf28caa2ccbe288a92c8bd284a82c4bc284a72c0bb280a62bcba27ca52b8b9278a42b4b8274a32b0b7270a22acb626ca12a8b526ca12a8b5268a02a4b42689f2a0b32649e29cb22609d298b125c9c294b0
        else
          0x3dd02449253d901445243d500441233d0ff43d223d0ff43d213ccfe439203ccfe4351f3c8fd4311e3c4fc42d1d3c0fb4291c3bcfa4251b3b8f94211a3b4f841d193b0f7419183b0f7419183acf6415173a8f5411163a4f440d153a0f34091439cf240513398f140112394f03fd11390ef3f91038cee3f50f388ed3f10e388ed3f10e388ed3f10d384ec3ed0c384eb3e90b380ea3e50a380ea3e50a380ea3e10937ce93dd08378e83d907374e73d506370e63d10536ce53cd04368e43c903368e33c502368e33c101368e33c100368e33c100364e23bcff360e13b8fe35ce03b4fd358df3b0fc358df3b0fc354de3acfb350dd3a8fa34cdc3a4f9348db3a0f8344da39cf7340d9398f633cd8394f5338d7390f4334d638cf3334d6388f2330d5384f1330d5384f132cd4380f0328d337cef324d2378ee324d2378ed320d1374ec
      else
        if i < 6 then
          0x4a137529614a1375256049d365215f4993551d5e495345195d495345195c495335155b491325115a491325115a48d3150d5948930509584852f505574812e501564812e5015647d2d4fd554792c4f9544752b4f5534712a4f15246d294ed5146d294ed50469284e94f465274e54e461264e14d45d254dd4c459244d94b455234d54a455234d549451224d14844d214cd4744d214cd47449204c9464451f4c5454411e4c1444411e4bd4343d1d4b94243d1c4b5414391b4b1404351a4ad3f431194a93e42d184a53d42d184a53d42d184a53c429174a13b4251649d3a4251549939421144953841d13491374191248d364151148935411104853440d0f481334090e47d324050d479314010c475303fd0b4712f3f90a46d2e3f90a4692d3f5094652c3f1084612b3ed0745d2a3e906459293e505455283e104451273e10344d26
        else
          0x56d6c6119d56d6c60d9c5696b6099b5656a6059a561696019955d685fd98559675f997559675f997555665f596551655f19554d645ed94549635e993545625e592541615e19153d605dd905395f5d98f5355e5d58e5355e5d18d5315d5cd8c52d5c5c98b5295b5c58a5255a5c189525595bd88525595bd88521585b987521585b58651d575b185519565ad84515555a983511545a58250d535a1815095259d80505515997f501505957e4fd4f5917d4f94e58d7c4f54d5897b4f14c5857a4f14c5857a4ed4b581794ed4b57d784e94a579774e549575764e148571754e148571754dd4756d744d946569734d545565724d545565714d545561704d14455d6f4d1435596e4cd425556d4c9415516c4c54054d6b4c13f5496a4bd3e545694b93d541684b53c53d674b13b539664ad3a535654a939531644a939531634a53852d62
  else
    if i < 10 then
      if i < 8 then
        0x639a26edd8635a16e9d7631a06e5d662d9f6e1d56299e6ddd46259d6d9d36219c6d5d261d9b6d1d16199a6cdd06199a6c9cf615996c5ce611986c1cd60d976bdcc609966b9cb605956b5ca601946b1c95fd936adc85f9926a9c75f5916a5c65f5906a1c55f5906a1c45f18f69dc35f18f69dc35ed8e699c25e98d695c15e58c691c05e18b68dbf5dd8a689be5dd8a689bd5dd8a689bd5dd89685bc5d988681bb5d58767dba5d186679b95cd85675b85c984671b75c58366db65c182669b55bd81665b45b980661b35b57f65db25b17e659b15ad7d655b05a97c651af5a57b64dae5a57b64dae5a17a649ad59d79645ac59978641ab5997763daa5997763da959576639a859175635a758d74631a65897362da558572629a458171625a358171625a357d70621a25796f61da15756e619a05756e619a05716d6159f5716d6159e
      else
        if i < 9 then
          0x701d77ce136fdd67ca126f9d57c6116f5d47c2106f1d37be0f6edd27ba0e6edd27ba0e6e9d17b60d6e5d07b20c6e1cf7ae0b6ddce7aa0a6d9cd7a6096d5cc7a2086d1cb79e076cdca79a066c9c9796056c5c8792046c1c778e036bdc678a026b9c5786016b5c4782006b1c377dff6b1c377dfe6adc2779fd6a9c1775fc6a5c0771fb6a1bf76dfa6a1bf769f969dbe765f8699bd761f7695bc75df6691bb759f568dba755f4689b9751f3689b974df2689b8749f1685b7745f0681b6741ef681b6741ef67db573dee679b4739ed675b3735ec675b3735eb675b3735eb671b2731ea66db172de9669b0729e8665af725e7661ae721e665dad71de565dad71de4659ac719e3655ab715e2655ab715e2655aa711e1651a970de064da8709df649a7705de649a7701dd649a7701dd645a66fddc641a56f9db63da46f5da639a36f1d9
        else
          0x7c60a8a64e7c60a8a64d7c2098a24c7be0889e4b7ba0789a4a7b606896497b205892487b205892477ae0488e467aa0388a457aa0388a457a602886447a201882437a20087e4279dff87a41799fe87640795fd8723f791fc86e3e78dfb86a3d789fa8663c789fa8623b789fa8623b785f985e3a781f885a3977df785638779f685237775f584e36775f584e36775f584e35771f484a3476df384633769f284232765f183e31765f083a30761ef8362f75dee8322e759ed82e2d755ec82a2c755ec82a2c751eb8262b74dea8222a749e981e29745e881a28745e881a28745e881627741e78122673de680e25739e580a24735e480623731e380222731e38022172de27fe20729e17fa1f729e17f61e725e07f21d721df7ee1c71dde7ea1b719dd7e61a715dc7e219711db7de1870dda7da17709d97d616705d87d215701d77ce14
    else
      if i < 12 then
        if i < 11 then
          0x8923f9868988e3e9828888a3d97e878863c97a868823b9768587e3a9728487e3a9728387a3996e828763896a818763896a81872379668086e369627f86a3595e7e8663495a7d862339567c85e329527b85a3194e7a8563094a798522f9467884e2e9427784a2d93e7684a2d93a7584a2d93a748462c936738422b932728422b9327283e2a92e7183a2992a70836289266f832279226e832279226d82e2691e6c82a2591a6b826249166a822239126981e2290e6881e2290e6881a2190a6781620906668161f902658121e8fe6480e1d8fa6380a1c8f6628061b8f2618061b8ee608021a8ea5f7fe198e65e7fa188e25d7f6178de5c7f6168da5b7f2158d65a7ee148d2597ea138ce587ea138ce587e6128ca577e2118c6567de108c2557da0f8be547d60e8ba537d60e8ba537d20d8b6527d20d8b2517ce0c8ae507ca0b8aa4f
        else
          0x95673a66c395272a62c295272a62c294e71a5ec194a70a5ac09466fa56bf9466fa52be9426ea4ebd9426ea4ebd93e6da4abc93a6ca46bb9366ba42ba9326aa3eb99326aa3ab892e69a36b792a68a32b692667a2eb592666a2ab492265a26b392265a26b391e64a22b291a63a1eb191662a1ab091662a1aaf91261a16ae90e60a12ad90a5fa0eac9065ea0aab9025da06aa8fe5ca02a98fa5b9fea88f65a9faa78f2599f6a68ee589f2a58ea579eea48e6569eaa38e2559e6a28e2559e6a28de549e2a18da539dea08d6529da9f8d2519d69e8d2519d69e8ce509d29d8ca4f9ce9c8ca4e9ca9b8c64d9c69a8c24c9c2998be4b9be988ba4a9ba978b6499b6968b2489b2958b2489ae948ae479aa938aa469a6928aa459a2918aa459a2918a64499e908a24399a8f89e429968e89e429928d89a4198e8c8964098a8b8923f9868a
      else
        if i < 13 then
          0xa22a9b46ffa1ea8b42fea1ea8b42fea1aa7b3efda1aa6b3afca16a5b36fba12a4b32faa0ea3b2ef9a0ea3b2ef8a0aa2b2af7a06a1b26f6a02a0b22f59fe9fb1ef49fa9eb1af39f69db16f29f29cb12f19ee9bb0ef09ea9ab0aef9e699b06ee9e298b02ed9de97afeec9da96afaeb9da96afaea9d695af6e99d695af6e99d294af2e89ce93aeee79ca92aeae69c691ae6e59c691ae6e49c290ae2e39be8fadee29ba8eadae19ba8dad6e09b68cad2df9b28bacede9ae8aacadd9aa89ac6dc9a688ac2db9a688ac2db9a287abeda99e86abad999a85ab6d899684ab2d799684ab2d699684aaed599283aaad498e82aa6d398a81aa2d298680a9ed19827fa9ad09827fa9ad09827ea96cf9827ea92ce97e7da8ecd97a7ca8acc9767ba86cb9727aa82ca96e79a7ec996a78a7ac896677a76c796276a72c695e75a6ec595a74a6ac4
        else
          0xa66bab8f12a62b9b8b11a5eb8b8710a5ab7b830fa56b6b7f0ea52b5b7b0da52b5b7b0da52b5b7b0ca4eb4b770ba4ab3b730aa46b2b6f09a42b1b6b08a42b1b6b08a3eb0b6707a3aafb6306a36aeb5f05a32adb5b04a2eacb5703a2aabb5302a2aabb4f01a26aab4b00

def cached (a x : ℕ) : ℕ :=
  let w := wheel x
  if a = 0 then w else
    (page (w/64) >>> (40*(w%64) + 10*(a-1)))%1024

private abbrev Steps (x : ℕ) :=
  cached 1 x = cached 0 x - cached 0 (x/cutoff 1) ∧
  cached 2 x = cached 1 x - cached 1 (x/cutoff 2) ∧
  cached 3 x = cached 2 x - cached 2 (x/cutoff 3) ∧
  cached 4 x = cached 3 x - cached 3 (x/cutoff 4)

private def stepOK (x : ℕ) := decide (Steps x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allSteps : allOK stepOK 4096 0 = true := by
  exact
    (joinOK (f := stepOK) 2048 2048 0
      (joinOK (f := stepOK) 1024 1024 0
        (joinOK (f := stepOK) 512 512 0
          (joinOK (f := stepOK) 256 256 0
            (joinOK (f := stepOK) 128 128 0
              (joinOK (f := stepOK) 64 64 0
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 128
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 256
              (joinOK (f := stepOK) 64 64 256
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 384
                (by decide +kernel)
                (by decide +kernel))))
          (joinOK (f := stepOK) 256 256 512
            (joinOK (f := stepOK) 128 128 512
              (joinOK (f := stepOK) 64 64 512
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 640
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 768
              (joinOK (f := stepOK) 64 64 768
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 896
                (by decide +kernel)
                (by decide +kernel)))))
        (joinOK (f := stepOK) 512 512 1024
          (joinOK (f := stepOK) 256 256 1024
            (joinOK (f := stepOK) 128 128 1024
              (joinOK (f := stepOK) 64 64 1024
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 1152
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 1280
              (joinOK (f := stepOK) 64 64 1280
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 1408
                (by decide +kernel)
                (by decide +kernel))))
          (joinOK (f := stepOK) 256 256 1536
            (joinOK (f := stepOK) 128 128 1536
              (joinOK (f := stepOK) 64 64 1536
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 1664
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 1792
              (joinOK (f := stepOK) 64 64 1792
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 1920
                (by decide +kernel)
                (by decide +kernel))))))
      (joinOK (f := stepOK) 1024 1024 2048
        (joinOK (f := stepOK) 512 512 2048
          (joinOK (f := stepOK) 256 256 2048
            (joinOK (f := stepOK) 128 128 2048
              (joinOK (f := stepOK) 64 64 2048
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 2176
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 2304
              (joinOK (f := stepOK) 64 64 2304
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 2432
                (by decide +kernel)
                (by decide +kernel))))
          (joinOK (f := stepOK) 256 256 2560
            (joinOK (f := stepOK) 128 128 2560
              (joinOK (f := stepOK) 64 64 2560
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 2688
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 2816
              (joinOK (f := stepOK) 64 64 2816
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 2944
                (by decide +kernel)
                (by decide +kernel)))))
        (joinOK (f := stepOK) 512 512 3072
          (joinOK (f := stepOK) 256 256 3072
            (joinOK (f := stepOK) 128 128 3072
              (joinOK (f := stepOK) 64 64 3072
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 3200
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 3328
              (joinOK (f := stepOK) 64 64 3328
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 3456
                (by decide +kernel)
                (by decide +kernel))))
          (joinOK (f := stepOK) 256 256 3584
            (joinOK (f := stepOK) 128 128 3584
              (joinOK (f := stepOK) 64 64 3584
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 3712
                (by decide +kernel)
                (by decide +kernel)))
            (joinOK (f := stepOK) 128 128 3840
              (joinOK (f := stepOK) 64 64 3840
                (by decide +kernel)
                (by decide +kernel))
              (joinOK (f := stepOK) 64 64 3968
                (by decide +kernel)
                (by decide +kernel)))))))

private theorem step {a x : ℕ} (ha : a < 4) (hx : x < 4096) :
    cached (a+1) x = cached a x - cached a (x/cutoff (a+1)) := by
  have h : Steps x := of_decide_eq_true (getOK 4096 0 x (Nat.zero_le _) (by omega) allSteps)
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem correct (a : ℕ) : ∀ x : ℕ, a ≤ 4 → x < 4096 → cached a x = phi x (cutoff a) := by
  induction a with
  | zero =>
    intro x _ _
    exact wheel_correct x
  | succ a ih =>
    intro x ha hx
    have h1 := ih x (by omega) hx
    have hy : x/cutoff (a+1) < 4096 := lt_of_le_of_lt (Nat.div_le_self x _) hx
    have h2 := ih (x/cutoff (a+1)) (by omega) hy
    have hs := phi_step (cutoff_next a (by omega)) x
    rw [step (a := a) (x := x) (by omega) hx, h1, h2]
    omega

def terminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=
  if a ≤ 4 ∧ x < 4096 then some (cached a x) else Machine.fixedTerminal small a x

theorem terminal_spec {small : ℕ → ℕ} (fs : Machine.Facts small) {a x v : ℕ}
    (ha : a < 1868) (hx : x < Machine.xBound) (he : terminal small a x = some v) :
    phi x (cutoff a) = v := by
  by_cases h : a ≤ 4 ∧ x < 4096
  · have eq : cached a x = v := Option.some.inj (by simpa only [terminal, if_pos h] using he)
    exact (correct a x h.1 h.2).symm.trans eq
  · exact Machine.fixedTerminal_spec fs ha hx (by simpa only [terminal,if_neg h] using he)

end A257926Finite.Legendre.SmallPhi
