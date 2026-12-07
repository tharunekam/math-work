import W51CombCertificate

namespace W51.CanonicalComb

private def chunk (n : Nat) :=
  if n<64 then
    if n<32 then
      if n<16 then
        if n<8 then
          if n<4 then
            if n<2 then
              if n<1 then
                0x7f6ae08ffcb037dc02cac0a05395c1a39e90000de080000
              else
                0x7d7aa0f476f04cfa41f63ee024ca84a97550548aa09d10c
            else
              if n<3 then
                0x7a3be0828fb00d6f02c46da043e6c1d65790475ce095a50
              else
                0x4e85a0db0df044a941bf57e0463d849012506c6fa0bee5c
          else
            if n<6 then
              if n<5 then
                0x5926e0f6e0b01bc002db6ca043e1c1d53a904771e0e68c0
              else
                0x2db6a0e3c2f0739e41a0eae01ece848931506116a0a25cc
            else
              if n<7 then
                0x27fe09c73b000b302e341a01072c1b3bb907428e0c1910
              else
                0x6411a08001f0596541cd33e01f098497ae505863a0ab11c
        else
          if n<12 then
            if n<10 then
              if n<9 then
                0x244ae0d89cb06a7c02c7a0a05ab5c1d7be9008ade09b600
              else
                0x1f1aa0eb16f0685a41809ee02fea87d41550786aa0edf0c
            else
              if n<11 then
                0x63dbe0842fb0090f02b80da019c6c18c379044fce0a8050
              else
                0x33e5a0bcadf0678941bab7e067dd85ddf250194fa0fb45c
          else
            if n<14 then
              if n<13 then
                0x2686e08f00b0026002f74ca01101c19a1a904511e0b76c0
              else
                0x46d6a0daa2f039be41c84ae0492e8596915010b6a0a43cc
            else
              if n<15 then
                0x52dfe0bd93b0459302e421a01f52c1fd1b903288e0c2710
              else
                0x1371a0fd61f0318541c293e0642985924e507e03a0d671c
      else
        if n<24 then
          if n<20 then
            if n<18 then
              if n<17 then
                0x1a6ae0aefcb00edc028dc0a00695c1ca9e902f0de091000
              else
                0x247aa09b76f053fa41813ee055ca84ac75506b8aa0ca10c
            else
              if n<19 then
                0x6b3be0958fb0626f02ad6da000e6c1e35790605ce0e6a50
              else
                0x5585a0aa0df007a941c857e0393d848f1250356fa091e5c
          else
            if n<22 then
              if n<21 then
                0x3426e0cde0b072c002826ca01ae1c1e63a901e71e0a18c0
              else
                0x22b6a0a4c2f0369e41d5eae065ce849231502216a0c35cc
            else
              if n<23 then
                0x697fe0ad73b04bb302ee41a05772c1aabb900f28e0dc910
              else
                0x4311a0a501f01c6541e633e0480984beae500163a0d611c
        else
          if n<28 then
            if n<26 then
              if n<25 then
                0x2b4ae0979cb0137c02dca0a01db5c1e2be905fade0b0600
              else
                0x581aa0b816f0455a41b79ee07cea88831550016aa08ef0c
            else
              if n<27 then
                0x6dbe0c12fb0200f02d50da02ac6c1d1379031fce0df050
              else
                0x40e5a0b1adf048894189b7e006dd85d4f250604fa09645c
          else
            if n<30 then
              if n<29 then
                0x7786e0c000b0236002c64ca01e01c1e91a904e11e0e66c0
              else
                0x13d6a0cba2f03ebe41fb4ae0082e85b5915011b6a0853cc
            else
              if n<31 then
                0x1dfe0b293b0069302cb21a06e52c1941b907d88e085710
              else
                0x2e71a0f661f05e8541e193e02b29859d4e503503a0a771c
    else
      if n<48 then
        if n<40 then
          if n<36 then
            if n<34 then
              if n<33 then
                0x396ae089fcb025dc02d8c0a04d95c1f59e900a0de0b6000
              else
                0x277aa0d676f02afa41883ee01aca84af75500e8aa09b10c
            else
              if n<35 then
                0x583be0a08fb0176f02ce6da069e6c1c45790315ce0eba50
              else
                0x7885a0bd0df042a941cd57e04c3d84fa12504a6fa08ce5c
          else
            if n<38 then
              if n<37 then
                0x6b26e084e0b00dc002b56ca011e1c1eb3a906971e0948c0
              else
                0x4fb6a0b9c2f0459e41ceeae050ce84bb31503716a0945cc
            else
              if n<39 then
                0x447fe0e673b03ab302c541a06672c1d9bb900228e0f7910
              else
                0x2211a0fa01f03765419b33e0450984cdae504263a08d11c
        else
          if n<44 then
            if n<42 then
              if n<41 then
                0x124ae0a69cb0647c02eda0a07cb5c195be906aade095600
              else
                0x4d1aa08516f02e5a41e29ee029ea868a15505a6aa0b7f0c
            else
              if n<43 then
                0x31dbe0ae2fb07b0f028e0da043c6c1ce379072fce08a050
              else
                0x5e5a09aadf0658941e4b7e03ddd85fff2502f4fa0d545c
          else
            if n<46 then
              if n<45 then
                0x1486e0a100b01c6002a94ca01f01c1981a906b11e0e96c0
              else
                0x54d6a0c4a2f003be41e64ae02b2e8590915036b6a0d23cc
            else
              if n<47 then
                0x30dfe0a793b01793028e21a07152c1d71b902888e0b4710
              else
                0x2571a0df61f0338541cc93e04a2985944e504403a0e871c
      else
        if n<56 then
          if n<52 then
            if n<50 then
              if n<49 then
                0x206ae0a8fcb058dc02d7c0a01c95c1e49e90690de0df000
              else
                0x227aa0a976f039fa419f3ee077ca84fa7550058aa0bc10c
            else
              if n<51 then
                0x4d3be0978fb06c6f029f6da006e6c1d957905a5ce0c0a50
              else
                0x7f85a0dc0df075a941da57e07f3d849d12507f6fa0abe5c
          else
            if n<54 then
              if n<53 then
                0x3226e0efe0b070c0028c6ca07ce1c1c83a901471e0938c0
              else
                0x4cb6a0eec2f0749e418beae007ce84a031507016a09d5cc
            else
              if n<55 then
                0x6b7fe0d773b075b302b841a07d72c1f0bb902528e0fa910
              else
                0x5911a0ef01f00e6541a033e07e0984a4ae505f63a0b811c
        else
          if n<60 then
            if n<58 then
              if n<57 then
                0x94ae0a19cb0397c028ea0a03fb5c1e0be9011ade086600
              else
                0x2e1aa0de16f00f5a41b59ee05eea869d15507f6aa0bcf0c
            else
              if n<59 then
                0x10dbe0fb2fb00e0f029b0da004c6c1d337905bfce0a5050
              else
                0x2e5a0bfadf00e8941bfb7e028dd85d6f2501a4fa0c045c
          else
            if n<62 then
              if n<61 then
                0x7186e0a600b0396002c84ca07401c18b1a903411e0986c0
              else
                0x5dd6a0eda2f070be419d4ae0362e85b391506bb6a0b33cc
            else
              if n<63 then
                0x7fdfe09893b00893028921a06452c1ee1b902b88e0cb710
              else
                0x5471a0f461f0588541df93e0492985d34e502303a0a171c
  else
    if n<96 then
      if n<80 then
        if n<72 then
          if n<68 then
            if n<66 then
              if n<65 then
                0x76ae0a7fcb07fdc0282c0a02b95c1cb9e90780de088000
              else
                0x157aa0ec76f024fa41ee3ee04cca84d175507c8aa09510c
            else
              if n<67 then
                0x123be0ea8fb0156f02ec6da05be6c19e57904f5ce0eda50
              else
                0x685a0830df02ca941f757e01e3d84f81250246fa0f6e5c
          else
            if n<70 then
              if n<69 then
                0x126e0eee0b023c002e36ca02be1c1cd3a906f71e0ce8c0
              else
                0x55b6a08bc2f02b9e41d8eae056ce84b131500916a0ea5cc
            else
              if n<71 then
                0x5a7fe08473b078b302ab41a04872c1fbbb901c28e0a9910
              else
                0x6c11a0a801f0116541c533e0170984efae506063a09311c
        else
          if n<76 then
            if n<74 then
              if n<73 then
                0x6c4ae0f09cb0127c02efa0a012b5c1efbe9070ade0b3600
              else
                0x771aa08316f0405a41f89ee017ea88cc1550706aa095f0c
            else
              if n<75 then
                0x1bdbe0fc2fb0310f02f00da001c6c1d437902cfce0d0050
              else
                0xbe5a0d4adf00f8941b2b7e06fdd8585f250214fa0b345c
          else
            if n<78 then
              if n<77 then
                0x2e86e0a700b00a60028f4ca02901c1f21a903d11e0df6c0
              else
                0x6ed6a092a2f021be41d04ae0312e85be915018b6a08c3cc
            else
              if n<79 then
                0x3adfe0c593b04d9302ec21a03752c1c51b903a88e08a710
              else
                0x4b71a0f561f0198541ea93e00c2985ca4e507603a0ee71c
      else
        if n<88 then
          if n<84 then
            if n<82 then
              if n<81 then
                0x26ae0c6fcb076dc0295c0a01e95c1d29e90170de0a9000
              else
                0x2c7aa09376f01bfa41a93ee00dca84c47550238aa0f210c
            else
              if n<83 then
                0x233be0ed8fb07a6f02856da038e6c1eb5790685ce0dea50
              else
                0x7d85a0920df06fa941e057e0113d84b712505d6fa099e5c
          else
            if n<86 then
              if n<85 then
                0x4c26e0b5e0b04ac0029a6ca002e1c18e3a902671e0b98c0
              else
                0x4ab6a09cc2f03e9e41adeae05dce84da31507a16a0ab5cc
            else
              if n<87 then
                0x317fe0e573b023b302f641a01f72c1b2bb900728e0b4910
              else
                0x7b11a0ed01f0746541ee33e0700984d6ae506963a0ce11c
        else
          if n<92 then
            if n<90 then
              if n<89 then
                0x434ae0df9cb05b7c02c4a0a075b5c18abe9027ade0a8600
              else
                0x701aa08016f00d5a419f9ee044ea87db1550796aa0c6f0c
            else
              if n<91 then
                0x3edbe0e92fb0180f02dd0da022c6c1d9379069fce097050
              else
                0x58e5a0b9adf0008941a1b7e00edd85ecf250084fa0de45c
          else
            if n<94 then
              if n<93 then
                0x6f86e09800b00b6002ae4ca05601c1a11a903611e0ae6c0
              else
                0xbd6a0c3a2f006be41834ae0202e85ed915029b6a0cd3cc
            else
              if n<95 then
                0x19dfe0ea93b04e93028321a01652c1bc1b904588e0cd710
              else
                0x2671a0ce61f0068541d993e0132985b54e502d03a0cf71c
    else
      if n<112 then
        if n<104 then
          if n<100 then
            if n<98 then
              if n<97 then
                0x516ae0b1fcb04ddc02d0c0a07595c1ed9e90020de08e000
              else
                0xf7aa0ce76f072fa41f03ee002ca84877550268aa0d310c
            else
              if n<99 then
                0x703be0888fb07f6f02d66da031e6c1cc5790195ce0d3a50
              else
                0x7085a0a50df07aa9418557e0543d84e21250526fa0f4e5c
          else
            if n<102 then
              if n<101 then
                0x3326e0ece0b065c002ad6ca009e1c1d33a905171e0fc8c0
              else
                0x67b6a0c1c2f03d9e4186eae028ce84e331505f16a08c5cc
            else
              if n<103 then
                0xc7fe0fe73b002b3028d41a07e72c1d1bb905a28e0df910
              else
                0x6a11a08201f07f6541f333e02d0984a5ae500a63a0f511c
        else
          if n<108 then
            if n<106 then
              if n<105 then
                0x1a4ae0be9cb04c7c02c5a0a044b5c1cdbe9072ade09d600
              else
                0x151aa0dd16f0465a418a9ee001ea86921550626aa0cff0c
            else
              if n<107 then
                0x19dbe0e62fb0630f02960da03bc6c1c637905afce0e2050
              else
                0x6de5a092adf07d8941ccb7e035dd85f7f250674fa0dd45c
          else
            if n<110 then
              if n<109 then
                0xc86e0d900b0546002e14ca06701c1e01a901311e0916c0
              else
                0x7cd6a0cca2f02bbe41ce4ae0032e858891507eb6a0ba3cc
            else
              if n<111 then
                0x18dfe09f93b00f9302e621a07952c1cf1b907088e08c710
              else
                0x4d71a09761f03b85418493e0322985cc4e507c03a0e071c
      else
        if n<120 then
          if n<116 then
            if n<114 then
              if n<113 then
                0x386ae0b0fcb060dc02dfc0a07495c18c9e90010de0c7000
              else
                0x1a7aa08176f021fa41c73ee04fca84a275506d8aa09410c
            else
              if n<115 then
                0x353be0af8fb0646f02d76da02ee6c1915790125ce0c8a50
              else
                0x4785a0e40df06da941a257e0473d84b51250276fa0e3e5c
          else
            if n<118 then
              if n<117 then
                0x5a26e087e0b078c002a46ca044e1c1c03a905c71e0db8c0
              else
                0x24b6a0a6c2f05c9e41b3eae03fce84c831502816a0d55cc
            else
              if n<119 then
                0x137fe0ff73b07db3029041a04572c188bb905d28e0a2910
              else
                0x3111a09701f0066541f833e0160984dcae504763a09011c
        else
          if n<124 then
            if n<122 then
              if n<121 then
                0x314ae0d99cb0617c02e6a0a037b5c1a8be9069ade08e600
              else
                0x261aa0b616f0675a41dd9ee026ea86a51550176aa0c4f0c
            else
              if n<123 then
                0x8dbe0c32fb0360f02f30da07cc6c1ab379063fce0ad050
              else
                0x5ae5a0d7adf0168941a7b7e070dd859ef250424fa09845c
          else
            if n<126 then
              if n<125 then
                0x2986e0ee00b0516002e04ca04c01c1f31a902c11e0d06c0
              else
                0x55d6a0e5a2f018be41e54ae05e2e859b915053b6a0ab3cc
            else
              if n<127 then
                0x57dfe0a093b0109302f121a00c52c1861b906388e0a3710
              else
                0x1c71a0cc61f0408541b793e0112985db4e502b03a0a971c

def record (n : Nat) := ((chunk (n/8)) >>> (24*(n%8))) % (2^24)

theorem origin : state record 0=0 := by decide +kernel

#print axioms origin
end W51.CanonicalComb
