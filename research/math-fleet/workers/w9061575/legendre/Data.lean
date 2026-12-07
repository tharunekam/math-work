import Check

namespace A257926Finite.Legendre

private def cutoffPage (k : ℕ) : ℕ :=
  if k < 15 then
    if k < 7 then
      if k < 3 then
        if k < 1 then
          0x54414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b
        else
          if k < 2 then
            0xb9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b
          else
            0x12a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef
      else
        if k < 5 then
          if k < 4 then
            0x19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b1
          else
            0x217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f
        else
          if k < 6 then
            0x29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869
          else
            0x31dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b
    else
      if k < 11 then
        if k < 9 then
          if k < 8 then
            0x39c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c83
          else
            0x421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e75
        else
          if k < 10 then
            0x4ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091
          else
            0x539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b9
      else
        if k < 13 then
          if k < 12 then
            0x5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505
          else
            0x646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed
        else
          if k < 14 then
            0x6d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931
          else
            0x7695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b59
  else
    if k < 22 then
      if k < 18 then
        if k < 16 then
          0x7ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda7
        else
          if k < 17 then
            0x88c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e011
          else
            0x91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e239
      else
        if k < 20 then
          if k < 19 then
            0x9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f
          else
            0xa40e8f7a3b68dfa36e8d9a3568c1a2f68bba27e897a206875a19e861a17685ba146849a0fe83da0c6821a07e81ba04e80da01e8039fbe7e39f467c59f067b99ece7af9e9e79d9e6e7959dfe7779dce76d9dae75f9d567539d367379cd67199c5e6f59bbe6dd9b566cb9b266c39ace6ad
        else
          if k < 21 then
            0xadbeb6dada6b55ad3eb4bacfeb3dacceb31ac9eb13abeeaf1abaeae3ab76acdab16abbaae6a9daa5ea8baa26a83a9cea6da9aea65a97ea55a93ea2fa896a1da84ea01a7ce9eda7a69e3a75e9d5a70e9bfa6ae9a7a68699ba63e987a60e975a5be969a59695da51e93fa48e921a446905
          else
            0xb81ee03b806ddfb74edc7b716db5b6ceda9b686d9db626d71b596d61b536d49b50ed3bb47ed1db41ecffb3bece9b38ece1b36eccfb32ecb7b2cecadb27ec93b21ec81b1dec69b166c57b106c39b0d6c2fb08ec17b03ec09aff6bf9afcebebaf9ebcdaef6ba9ae96ba3ae66b97ae36b7b
    else
      if k < 26 then
        if k < 24 then
          if k < 23 then
            0xc15703bc0df029c08f00dc006ff9bfd6fedbf9efddbf6efd1bf3efc3becefabbe96f83be06f7dbdd6f6fbd5ef51bd36f4bbd16f41bca6f27bc46f0bbc26f05bbaeee7bb4eecdbb0eec1badeeb1ba96ea3ba76e97ba4ee85b9fee79b9bee5bb95ee3fb8e6e37b8cee2db896e1fb866e0d
          else
            0xc9ef277c9d726fc9af263c977259c8d7229c877217c857209c7ff1f7c7b71dbc7571c7c70f1b1c6a719fc667191c5ff173c5b7167c58715dc52f145c50f139c4b7127c487119c427103c3f70fbc3bf0e5c37f0d7c3470cbc31f0bfc2e70a9c28f095c247085c1f7079c1c7067c16f059
        else
          if k < 25 then
            0xd3c74e1d34f4c9d2ef4afd29749dd25f491d22f481d1b7469d18f457d157445d0df41bd067413d03f401cff73f1cfaf3d3cf2f3c1cee73adce8f3a1ce0f37fcde7373cdaf367cd7f35bcd1f341ccd732fccaf325cc1f2f9cbcf2edcba72d1cb3f2cbcb272b7cacf2adca9f29fca6728d
          else
            0xdd7774fdd27745dcff71bdc1f703dc076f7dba76e3db476cddaef6b9dabf6adda3f68bd9b766bd987659d94f64fd93763bd8df635d8c7623d847607d8175efd79f5ddd7575c3d6ff5bdd6df5a1d66f599d63f58dd60757dd5ef577d5c756fd597551d50753bd4cf52dd477517d4274ff
      else
        if k < 28 then
          if k < 27 then
            0xe6ef9b3e6bf9a7e68799be657991e62f983e5f7979e5af95be537941e4f792fe4a7925e48f91de4078ffe38f8e1e3778d7e3578cfe3278c5e2df8a7e26788fe1f7871e1bf865e17f857e14f84be11f841e0d7833e08780be0177f7dfcf7f1df7f7d5df277abdea77a3de3777fddd7761
          else
            0xf037c01efffbf5ef8fbe1ef5fbd1ef2fbc3eee7bb7eeb7ba7ee97b9fee6fb89ee07b7bedc7b5fed67b53ed17b39ecb7b23ec87b1bec47b03ebf7af3ebafae5eb87ad5eb37ab7eaa7aa5ea1fa79e9b7a67e98fa5be947a4be8c7a2be89fa1fe857a13e80f9fbe7bf9ebe7979dde7379bf
        else
          if k < 29 then
            0xf98fe57f907e33f8bfe29f88fe1df847e0ff827e05f7cfdcff727dc1f6efdb5f6bfdabf677d97f647d85f5efd79f5d7d73f5bfd43f4ffd37f4cfd2df487d1ff46fd19f437d03f3dfcf1f37fcddf347cc7f2ffcb5f29fc97f227c85f1c7c6bf197c5bf14fc4ff10fc35f0a7c1ff05fc11
          else
            0xfb5fec9fb17ec3faffebdfae7ea1fa1fe81f9dfe65

def cutoff (n : ℕ) : ℕ := (cutoffPage (n/64) >>> (14*(n%64))) % 16384

private def wheelSmallPage (k : ℕ) : ℕ :=
  if k < 18 then
    if k < 9 then
      if k < 4 then
        if k < 2 then
          if k < 1 then
            0x70381c0d06830180c06030180b0582c160b05828140a0502412080402010070381c0e07038180c05028140a050281008040200c0602010080401008040201008040201008040200
          else
            0xd868341a0d068341a0d068341a0d06834190c86432180c05c2e170b8582c150a8542a140a05028140a05028130984c26130984824120904422110884422100803c1e0f078381c0e
        else
          if k < 3 then
            0x1409c4e271389c4e271389c4e26130944a25128944a241209048231188844221108442211088442201008040201007c3e1e0f0783c1e0f0783c1e0f0743a1c0e070381c0e06c361b
          else
            0x1a8d46a351a8d068341a0cc6633198cc6632190c46231188c46230180c0602f178b85c2e170b45a2c160b0582c160b0582c160ac562b158ac562b158ac562b158a85429148a45228
      else
        if k < 6 then
          if k < 5 then
            0x2190c8642211088441209008040200fc7e3f1f8fc7e3f1f8f87c3e1f0f87c3d1e8f47a3c1e0f0783c1e0ec763a1d0e874391c8e472391c8e070371b8dc6e371b8d86c361b0d86c35
          else
            0x2813c9e4f279389c4d269349a4c26130984c2612c964b2592c964a251249249249249248241209047239188c46231188c46231188c45229148a452291088442211088442210c8643
        else
          if k < 7 then
            0x2e974ba5d2e970b85c2e16cb65a2d168b4592c960b0582c160b0582c160b0572b958ac562b158ac562b158ac552a954aa552a950a8532994ca65229148a45229144a25028140a050
          else
            if k < 8 then
              0x351a8d469349a4d269349a0d0683419cce673399cce6633194ca6532990c86432190c86331988c46231188c46231188c46231184c26130980c05f2f97cbe5e2f178bc5e2f178bc5d
            else
              0x3b9dcee773b9d8ec753a9d4ea753a9d0e8743a1cce672391c8e472391c4e271389c0e070381c0e06f379bcde6f379bcde6e371b8dc6d369b0d86c361acd66a351a8d46a351a8d46a
    else
      if k < 13 then
        if k < 11 then
          if k < 10 then
            0x4221108844221108844220d068241209048241209048241205028040201007f3f9f8fc7e3f1f4fa7d3e9f4fa7c3e1ecf67b3d9ecf67a3d1e8f4793c9e0f0783c1e0f0783c1e0f077
          else
            0x49a49249148a4522904824120904823d1e8e472391c8e472351a8d46a351a8c46231188b45a2d168b45a29148a45229148944a21108844221108743a1d0e8743a190c86432150a84
        else
          if k < 12 then
            0x4fa793c9e4f2793c9d4ea753a9c4e271389c4e26d369b4da6d369b4da69349a4d26532994ca6532984c25d2e974ba592c964b2592c964b2552a954aa552a944a251289349a4d2693
          else
            0x56ab55aac562ad56ab55aa954a954aa552a8542a150a85429d4ea6532994ca6532994ca6532954aa45229148a351a8d46a351a8944a25128944a25128542a150a8542a050281409f
      else
        if k < 15 then
          if k < 14 then
            0x5d2e974b95cae572b95cae170b85c2dd6eb65b2d96cb55aad56ab55aad168b45a2d168b45a2cd66b359ac964b158ac562b0582bd5eaf57abd5eaf57abd5eae572b55aad56ab55aad
          else
            0x63b1d8ec763b1d8ec6633198cc562b1188c46230d86c26130984c160b0582c160b0582c06030180c0602fd7ebf5faf97cbe5f2f97cbe5f2f57abd5eaf178bc5e2f178bb5dae974ba
        else
          if k < 16 then
            0x6ab55aad46a34da6d369b4da6d269349a4d168b41a0d06833d9ecf67b3d9ece673399cce673359acc6633198cc6632d96cb65b2d96ca6532994ca6532592c964b2190c86432190c7
          else
            if k < 17 then
              0x71b89c4e271389c4e170b81c0e070381c0df6fb7dbede6f379bcde6f375badc6e371b8dc6e371b8dc6e36db6da6d369b4da6d369b4da6d365b2d86c361b0d76bb59acd66b355aad5
            else
              0x77bb9dcee773b5daed76bb5daed76bb1d8ec763b1d8ec763b1d8eb75badd6eb75ba9d4e974ba5d2e8743a1d0e8743a1d0e773b9dcee773b99cce673399cce572b95cae47238dc6e3
  else
    if k < 27 then
      if k < 22 then
        if k < 20 then
          if k < 19 then
            0x7dbedf6fa7d3e9f4fa7d3e5f2f97cbe5f2f87c3e1f0f87c3e1f0f77bbddeef67b3d5eaf57abd5eaf47a3d1e8f47a3d1e8f47a3cde6f379bcde6f379bc9e4f2793c5e2f0783c1e0ef
          else
            0x85426130884422110783c1a0d068341a0d068341a0d0582c12090482412090482412090381c0a05028140a050180c060300804020100803fdfefe7f3f9fcfe7f3f5fafd7ebf1f8fb
        else
          if k < 21 then
            0x8c45e2f178bc5a2d168b45a2d158ac562b158ac5229148a452291389c4a25128944a251188c46231188c4221108843e1f0e8743a1d0d86c361b0d86c32190b85c2e170b85c2a150a
          else
            0x9249249249248e472391c8a45229148a452291486432190c82412090482411f8fc7e3f1f8fc7e3f1e8f47a3d1d8ec72391c8e46e371a8d46a35198cc6633198cc6633188c4623118
      else
        if k < 24 then
          if k < 23 then
            0x99cca653198cc6633198cc6633198cc2612f97cbe5f2e974b65b2d96cb2592c964b2592c964ae572b95cae572a954aa552994ca251289449e4f2793c9e4f269349a4d26934964b24
          else
            0x9fcfe7f3f9fcfa7d3e9f4fa7d3e9f4f67b3d9ecf67b3c9e4f2793b9dcea753a9d4ea753a9d4ea75399cce271389c4e271379bcde6f369b4d66b359acd2693399cce673399cce6733
        else
          if k < 25 then
            0xa6532994ba5d2e974ba5d2a954aa552a954aa55269349a4d229147a3d1e8f47a3d1a8d46a35168b45a2d168b45a2d128944a25128943a1d0e8742a150a8542a15068340a0502813f
          else
            if k < 26 then
              0xad566b359acd66b358ac562b158ac55eaf56ab55aad56ab556ab55aad56ab54aa552a953a9d4ea753a9d4aa552a954aa551a8d42a150a8542a14fa7d3e9f4ea75369b4da6d369b4c
            else
              0xb45a2d168b459ecf66b359acd65b2d96cb65b2d92c963b1d8ec763b1d8ac562b1586c360b0582c15fafd7abd5eaf57abd5eaf57abd5daed72b95cae572b95cae572b95badd6ab55a
    else
      if k < 32 then
        if k < 29 then
          if k < 28 then
            0xbb5daed75badd2e974ba5cee772b95cae571b8dc6e371b8dc6e370b85c2e170b85bedf6fb7dbadd6eb75badd6db6db2d96cb65aed76bb5daed76ab55a6d369b4da6d368b45a2d168
          else
            0xc160b0581c0e070380c05feff7fbfdfafd7ebf5fafd7ebf5fafd7ebf5f6fb7cbe5f2f97cbe5eef77bbddeaf579bcde6f379bcde2f178bc5deef77bbddeef76bb5daed76bb5daed76
        else
          if k < 30 then
            0xc7e3b1d8ec763b1d8dc6e371b8cc662f178bc5e2f178ac562b158ac562b158ac56271388c46231188c46231188c461f0f86c361b0d85c2e130984c260f0783c1e0f0782c160b0582
          else
            if k < 31 then
              0xce673399cce66f379bcde6f379acd66b359acd66b359acd6673398cc6633197cbe5f2f97cbe5b2d95cae572b95cae532994ca6532993c9e4f2792c96472391c8e432190c8643218f
            else
              0xd56a753a9d4ea753a8d469f4fa7d3e9f4fa6d369b4da5d2e9349a4d269349a3d1e8f47a2d168b45a2d168743a1d0e8743a1d0e8341a0d067f3f9ecf67b3d9dcee773b9dcee73399c
      else
        if k < 34 then
          if k < 33 then
            0xdb6d76bb5daed76bb5daed76bb5daed369b4da6d369b4da6d369b3d9ecb65b2d96c763b0d86c361afd7ebf5fafd7ebb5dadd6eb75badd6eb359acd66af57abd5eaf57aad56ab55aa
          else
            0xe271389c3e1f0b85c2e170b85c2e170b85c1e0f0381c0e070381bfdfeff7fbfdfefb7dbedf6f77bbcde6f379bbddeef77bbddeeb75b9dcee773b9dcee773b9dcee371b7dbedf6fb6
        else
          if k < 35 then
            0xe8f43a1cfe7f3f9fcfe7f3b9dcee77379bcde6f379bcce673399cce673399cbe5f2f97cae572793c9e4f2391c7e3f1f8fc6e371b8dc6e371b8dc6e371b8dc6e37178bc5e2f1389c4
          else
            if k < 36 then
              0xeff7fbfdfeff7fbfdeef77bbdddeef73b9dcee76fb7dbedf6fb7daed767b3d9ecf67b3d8ec763b1d7ebf5badd6eb757abd5eaf57abd4ea753a9d4ea74fa7d2e974ba5d2e9747a3d1
            else
              0x783c1dfeff7fbfdf

def wheelSmall (n : ℕ) : ℕ := (wheelSmallPage (n/64) >>> (9*(n%64))) % 512

private def gapOK (a : ℕ) : Bool := decide (Gap (cutoff a) (cutoff (a+1)))

private def wheelOK (a : ℕ) : Bool := decide
  (wheelSmall (a+1) = wheelSmall a + if Good 11 (a+1) then 1 else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_0_96 : allOK gapOK 96 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_96_96 : allOK gapOK 96 96 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_192_96 : allOK gapOK 96 192 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_288_96 : allOK gapOK 96 288 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_384_96 : allOK gapOK 96 384 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_480_96 : allOK gapOK 96 480 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_576_96 : allOK gapOK 96 576 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_672_96 : allOK gapOK 96 672 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_768_96 : allOK gapOK 96 768 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_864_96 : allOK gapOK 96 864 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_960_96 : allOK gapOK 96 960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1056_96 : allOK gapOK 96 1056 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1152_96 : allOK gapOK 96 1152 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1248_96 : allOK gapOK 96 1248 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1344_96 : allOK gapOK 96 1344 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1440_96 : allOK gapOK 96 1440 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1536_96 : allOK gapOK 96 1536 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1632_96 : allOK gapOK 96 1632 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1728_96 : allOK gapOK 96 1728 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gapOK_1824_43 : allOK gapOK 43 1824 = true := by decide +kernel

private theorem gapOK_0_192 : allOK gapOK 192 0 = true :=
  joinOK 96 96 0 gapOK_0_96 gapOK_96_96

private theorem gapOK_288_192 : allOK gapOK 192 288 = true :=
  joinOK 96 96 288 gapOK_288_96 gapOK_384_96

private theorem gapOK_192_288 : allOK gapOK 288 192 = true :=
  joinOK 96 192 192 gapOK_192_96 gapOK_288_192

private theorem gapOK_0_480 : allOK gapOK 480 0 = true :=
  joinOK 192 288 0 gapOK_0_192 gapOK_192_288

private theorem gapOK_480_192 : allOK gapOK 192 480 = true :=
  joinOK 96 96 480 gapOK_480_96 gapOK_576_96

private theorem gapOK_768_192 : allOK gapOK 192 768 = true :=
  joinOK 96 96 768 gapOK_768_96 gapOK_864_96

private theorem gapOK_672_288 : allOK gapOK 288 672 = true :=
  joinOK 96 192 672 gapOK_672_96 gapOK_768_192

private theorem gapOK_480_480 : allOK gapOK 480 480 = true :=
  joinOK 192 288 480 gapOK_480_192 gapOK_672_288

private theorem gapOK_0_960 : allOK gapOK 960 0 = true :=
  joinOK 480 480 0 gapOK_0_480 gapOK_480_480

private theorem gapOK_960_192 : allOK gapOK 192 960 = true :=
  joinOK 96 96 960 gapOK_960_96 gapOK_1056_96

private theorem gapOK_1248_192 : allOK gapOK 192 1248 = true :=
  joinOK 96 96 1248 gapOK_1248_96 gapOK_1344_96

private theorem gapOK_1152_288 : allOK gapOK 288 1152 = true :=
  joinOK 96 192 1152 gapOK_1152_96 gapOK_1248_192

private theorem gapOK_960_480 : allOK gapOK 480 960 = true :=
  joinOK 192 288 960 gapOK_960_192 gapOK_1152_288

private theorem gapOK_1440_192 : allOK gapOK 192 1440 = true :=
  joinOK 96 96 1440 gapOK_1440_96 gapOK_1536_96

private theorem gapOK_1728_139 : allOK gapOK 139 1728 = true :=
  joinOK 96 43 1728 gapOK_1728_96 gapOK_1824_43

private theorem gapOK_1632_235 : allOK gapOK 235 1632 = true :=
  joinOK 96 139 1632 gapOK_1632_96 gapOK_1728_139

private theorem gapOK_1440_427 : allOK gapOK 427 1440 = true :=
  joinOK 192 235 1440 gapOK_1440_192 gapOK_1632_235

private theorem gapOK_960_907 : allOK gapOK 907 960 = true :=
  joinOK 480 427 960 gapOK_960_480 gapOK_1440_427

private theorem gapOK_0_1867 : allOK gapOK 1867 0 = true :=
  joinOK 960 907 0 gapOK_0_960 gapOK_960_907

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_0_128 : allOK wheelOK 128 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_128_128 : allOK wheelOK 128 128 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_256_128 : allOK wheelOK 128 256 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_384_128 : allOK wheelOK 128 384 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_512_128 : allOK wheelOK 128 512 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_640_128 : allOK wheelOK 128 640 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_768_128 : allOK wheelOK 128 768 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_896_128 : allOK wheelOK 128 896 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1024_128 : allOK wheelOK 128 1024 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1152_128 : allOK wheelOK 128 1152 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1280_128 : allOK wheelOK 128 1280 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1408_128 : allOK wheelOK 128 1408 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1536_128 : allOK wheelOK 128 1536 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1664_128 : allOK wheelOK 128 1664 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1792_128 : allOK wheelOK 128 1792 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_1920_128 : allOK wheelOK 128 1920 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_2048_128 : allOK wheelOK 128 2048 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_2176_128 : allOK wheelOK 128 2176 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem wheelOK_2304_6 : allOK wheelOK 6 2304 = true := by decide +kernel

private theorem wheelOK_0_256 : allOK wheelOK 256 0 = true :=
  joinOK 128 128 0 wheelOK_0_128 wheelOK_128_128

private theorem wheelOK_256_256 : allOK wheelOK 256 256 = true :=
  joinOK 128 128 256 wheelOK_256_128 wheelOK_384_128

private theorem wheelOK_0_512 : allOK wheelOK 512 0 = true :=
  joinOK 256 256 0 wheelOK_0_256 wheelOK_256_256

private theorem wheelOK_512_256 : allOK wheelOK 256 512 = true :=
  joinOK 128 128 512 wheelOK_512_128 wheelOK_640_128

private theorem wheelOK_896_256 : allOK wheelOK 256 896 = true :=
  joinOK 128 128 896 wheelOK_896_128 wheelOK_1024_128

private theorem wheelOK_768_384 : allOK wheelOK 384 768 = true :=
  joinOK 128 256 768 wheelOK_768_128 wheelOK_896_256

private theorem wheelOK_512_640 : allOK wheelOK 640 512 = true :=
  joinOK 256 384 512 wheelOK_512_256 wheelOK_768_384

private theorem wheelOK_0_1152 : allOK wheelOK 1152 0 = true :=
  joinOK 512 640 0 wheelOK_0_512 wheelOK_512_640

private theorem wheelOK_1152_256 : allOK wheelOK 256 1152 = true :=
  joinOK 128 128 1152 wheelOK_1152_128 wheelOK_1280_128

private theorem wheelOK_1536_256 : allOK wheelOK 256 1536 = true :=
  joinOK 128 128 1536 wheelOK_1536_128 wheelOK_1664_128

private theorem wheelOK_1408_384 : allOK wheelOK 384 1408 = true :=
  joinOK 128 256 1408 wheelOK_1408_128 wheelOK_1536_256

private theorem wheelOK_1152_640 : allOK wheelOK 640 1152 = true :=
  joinOK 256 384 1152 wheelOK_1152_256 wheelOK_1408_384

private theorem wheelOK_1792_256 : allOK wheelOK 256 1792 = true :=
  joinOK 128 128 1792 wheelOK_1792_128 wheelOK_1920_128

private theorem wheelOK_2176_134 : allOK wheelOK 134 2176 = true :=
  joinOK 128 6 2176 wheelOK_2176_128 wheelOK_2304_6

private theorem wheelOK_2048_262 : allOK wheelOK 262 2048 = true :=
  joinOK 128 134 2048 wheelOK_2048_128 wheelOK_2176_134

private theorem wheelOK_1792_518 : allOK wheelOK 518 1792 = true :=
  joinOK 256 262 1792 wheelOK_1792_256 wheelOK_2048_262

private theorem wheelOK_1152_1158 : allOK wheelOK 1158 1152 = true :=
  joinOK 640 518 1152 wheelOK_1152_640 wheelOK_1792_518

private theorem wheelOK_0_2310 : allOK wheelOK 2310 0 = true :=
  joinOK 1152 1158 0 wheelOK_0_1152 wheelOK_1152_1158

theorem cutoff_next (a : ℕ) (h : a < 1867) : Next (cutoff a) (cutoff (a+1)) := by
  apply next_of_gap
  exact of_decide_eq_true (getOK 1867 0 a (Nat.zero_le _) (by simpa using h) gapOK_0_1867)

theorem wheelSmall_correct (r : ℕ) (hr : r ≤ 2310) : phi r 11 = wheelSmall r := by
  induction r with
  | zero =>
    have he : wheelSmall 0 = 0 := by decide +kernel
    simpa [phi, roughSet] using he.symm
  | succ r ih =>
    have ht : wheelSmall (r+1) = wheelSmall r + if Good 11 (r+1) then 1 else 0 :=
      of_decide_eq_true (getOK 2310 0 r (Nat.zero_le _) (by omega) wheelOK_0_2310)
    rw [phi_succ, ih (by omega), ht]

def wheel (x : ℕ) : ℕ := wheelSmall (x % 2310) + (x / 2310) * 480

theorem wheel_correct (x : ℕ) : wheel x = phi x (cutoff 0) := by
  have h0 : cutoff 0 = 11 := by decide +kernel
  have hN : wheelSmall 2310 = 480 := by decide +kernel
  have hr := wheelSmall_correct (x % 2310) (by omega)
  have hb := phi_blocks wheel_divisors (x%2310) (x/2310)
  have hw := wheelSmall_correct 2310 (by decide)
  rw [hN] at hw
  rw [hr, hw] at hb
  have he : x%2310 + x/2310*2310 = x := by omega
  rw [he] at hb
  rw [h0]
  exact hb.symm

end A257926Finite.Legendre
