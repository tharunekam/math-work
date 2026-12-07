module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x17
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨135168, 28, 256, 0x3b5ab7b84000338ffe24a4f813a614e99c701097b9750868223037149c400c68396e12b81925e8fd0f3009f7ac01d32836a2fcd9db00315de60aadf8059a9bc2d1703f12fcf203683baaefc601402b145a4c27b838f4129f7c301eabc545e8283778d25ad8000a9ca0474cf81ea2fbc6c47031fa9344d0683dff5274644000da78dc3ab817b5f74497302e410cdadb282bfe35d5a30002cc5293d5f83b7f7f3bb970084a4f8d1b6837b77b3169400fd1c2398fb83b7cc09344302d89cd7eb0281bac14c400002d190af1e4f836890ec65c7002e9e1e04868278365a4dc4001a00b5552b8343d1a06cf3005573aec132834dfef781b0034a46e45edf81c4d37aa117001003288c3683cca9827414014aed19367b813a949053c3027ae0c55a8282ed6d8af9800093dd61a0cf81b7424e00470306faa1010682a161ddca4403c26eb40fab81297f46957303bf891bd1b2825e1aeeae300283b92b495f82e58ed04f970319f7959db681fb9dd3e29401d4a6c9dcfb81245e1a1043031484453f02821e10065c0000ed718bd24f83f35767c1c701e27c35d886837eaf9e71c401149581f92b80acd9d928f3035738c5c5328093c91705b000cb5097f2df81751a85b51703aac09318368397a209c81400426dccea7b82d6ce807fc300969c4a5682823408feb58003ab43f78ccf80530afb944702aa466ef506801c525e3e4402365ae05bab819887c9717300b2dbf775b283feb8c432300213f28bd55f811b276313970382183319b683f4e8b28e9403cc1d9900fb832e9b368c430359f1140302828320487800028d10f8a64f83b1ab867dc701e2b8a04c8680d3ff01f5c403702c68cd2b81fe4644f4f3016afec7793283fae3e1f9b000ed261246df82933f16b917008151b1b4368033aec79c1400c23d5b3e7b81c871d65bc3027bd6bb528282f6c8cee18001375305f8cf8316ad28f84703ea874719068306bbc71244002d8902f7ab812a54f5ed730082f883a9b2820b02042630030b937ec15f802abc13279701fb5843d5b6805cf554ba94004d8691e4fb8014334f884303a0a32f9702807b8e23640002fe0a80ea4f81aa94ae79c702d5a9067086838d93c169c4032a058e812b81188eda70f302573d1bfd328312aa5a3db003d75c628adf811f19450d1701e9aa90003681df4c67801403fcbfc9227b838c302a17c30050ba23fe82837ec6c00d8002cd731054cf83cda0ea8c470038015c6d0680e186a1e6440209840c23ab824c4447697303de19bb4db2826129b2fa30035250091d5f802107459b97024bb55271b68076455ef69400fd22a9f8fb802f52f2144301fd7b2ecb028093628d600001fad5b1be4f83889dd945c701310c1fe486810bc3b7edc4006b8cbeb52b81469bcc0cf30288e17d61328229050ca1b000d35ed53edf806064c1c1170073eadf2c368319d2df541402c64038967b83eeac3bb3c302297413fa8281f1734ed980015d5685c0cf836e6471a04700386d91a1068314cc19aa4403d99e7fefab831c8191b57301eec26971b283c0ec1f8e3000ab574ea95f82db1d196f9700fd9dfebdb68041e7c0c2940208c8c6bcfb83717201b04300bc295a1f02802ff9053c00007113c6f24f81d398e6e1c7020468b3788682c08ea191c4012fbdda592b8286cf2388f301ff70e6e5328286fd39e5b000139c7d52df835d4db395170039bc2d783681e87213681402c65ba54a7b8192161a9fc30253dd6ff68280ef2892958000f349a12ccf8008787a7447016cc7d1d50683097ab09e4400501a827bab838dc1ac117301cda5f315b28032ae1f9230034f0549f55f82610447f397008f3d7079b6824ddaf26e940092212de0fb817c8982ac4303f580da2302813c52bf9800007e29fc464f804de379ddc701a6d01a6c86813784c4d5c403f20fc42d2b833efa57d4f3021e1baad93281f18068d9b002d33909e6df81c0ccc5991701b8504d9436815dfefcbc1400138f0e9e7b813fc14b7bc302c2ebe7328283a95704818000b349e0d8cf805cc297984701939d64790681670e57b2440148b34617ab83049dd84d7301a929d5c9b282b1de36463001a3441a615f80c83443079700666c0b75b68368a6bb5a940370ce7144fb80054c0e6843028f2345f7028000000084000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 17 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 17 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 17 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 17 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (tape_leaf tape sound 17 456 1024 17 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 17 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 17 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 17 488 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 1000 1024 17 (by decide) (by decide +kernel)))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 17 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 17 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 17 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 17 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 17 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 17 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤17 ∧ gstep (tr (row n 135168)) (cut n+d)=false :=
  finish (q := 135168) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (135168 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x17
