module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x19
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨524289, 448, 512, 0x3fc0002000043aaf016c0004141296000004053f3bcc00042b11eee00004035be9ac00041c1de7c0000403392b0c00043540f72000041ced146c00042857bf0000041835c2cc000420eb1de000042de340ac00042fe730c000041d92500c00043d03482000041b2df96c00040d6aee00000413f973cc00042871f6e000040983b1ac00041fb77fc000043833430c00042f17ff2000043b480c6c00042fea570000043e15aacc0004056535e00004040f68ac00042bee78c000042d90b80c0004193b3020000418c9316c00043d734600000410a46bcc00043b445ee00004031459ac00040970d7c0000402e05b0c0004234b47200004336ce46c0004388e8f00000410b7f2cc00041a79cde000040d0c90ac0004003000c0000414dce00c000423f73820000404fb096c000419873e0000042e3063cc0004339086e000041d9ec1ac00042fe24fc00004292ff30c0004123b8f20000438c23c6c00043f3fe700000439305acc0004182c65e000043a4df8ac000429cf88c000042cba480c0004259b402000040f4e416c000434bcd600000436c6fbcc00040db5aee0000417ec29ac000400e527c000040b0ceb0c00042f0eb72000042614d46c000410c97f0000040cd202cc000408ba5de00004392880ac0004090a70c00004337c100c0004313a0820000405deb96c000428412e0000043fac33cc00041a2236e00004297e71ac00043256bfc000041c2f030c0004225dbf2000042c5b4c6c000406b5970000043eb0eacc0004200e75e00004257028ac000418c138c0000426a0f80c000439b87020000427bc716c00041c3a860000043a6babcc0004345d9ee00004006319ac0004025097c0000432fd9b0c00040c04872000042da9a46c00042c43cf0000041090b2cc0004123b8de000040181d0ac00042a3cc0c0000401ef200c000404227820000433ac496c0004387d7e0000041a2223cc00041146c6e00004187a81ac0004370d0fc0000407adb30c000403654f20000437fefc6c00043362a70000041b3b9acc00041a6925e000040bee38ac0004306648c00004084a880c000436af002000043920016c000404a79600000438783bcc00040576eee000040bc8e9ac0004180ee7c000041a8e2b0c000403b9f72000041900146c0004255abf00000417a4c2cc000432ba1de0000416d640ac000435a430c000043197500c00042e10482000040ddaf96c00041fa9ee0000042b5473cc00042196f6e000043420b1ac00042dac7fc00004170c430c00041a8eff2000043d7b0c6c00041f73570000040a78aacc00040aa035e0000438c468ac0004320f78c000042f17b80c00042ede30200004109c316c000416124600000432fd6bcc00042f595ee0000430a359ac00040505d7c000040ad35b0c00041d884720000401ade46c000439bb8f00000421bcf2cc000420f8cde00004077590ac00042e6100c000042229e00c00040eae382000041be6096c000402f23e0000043ed163cc0004327986e000043fc7c1ac0004199f4fc00004331cf30c000403668f2000043fdb3c6c0004293ee7000004328b5acc0004114565e00004182af8ac00041d1688c000042973480c00040c724020000432df416c00043c57d60000041f07fbcc00040caeaee00004228d29ac00043b0027c000041befeb0c00040175b720000428a9d46c00043b707f00000414cb02cc000412555de0000414a580ac0004321770c000043dbf100c00040d91082000043217b96c00042e082e0000041cf733cc0004028d36e0000416c371ac00041f87bfc000043ad2030c00040c0cbf20000426c24c6c00040a5e970000040885eacc000430b775e00004289928ac000429d638c000042ebbf80c00040ca7702000041b87716c00040beb8600000428ceabcc00043d629ee00004350a19ac00042ec997c00004371c9b0c0004344387200004076ca46c00042386cf0000042de5b2cc00040b288de0000431eed0ac000407d1c0c000042a5c200c0004242f782000041d87496c000429847e00000406d723cc00042ca1c6e0000418d181ac000415740fc0000414eab30c000404ee4f2000041509fc6c00040eada700000433e69acc0004057825e000041bf138ac00042c1748c000043d0b880c00042cb8002000041807016c00040b6a960000043a373bcc00041709eee000040a13e9ac000406d5e7c0000406812b0c00041b18f72000041b05146c0004228fbf0000041a3dc2cc000401831de000041dcb40ac0004170f30c00004260a500c0004331b482000043d55f96c00042e42ee000004364173cc00042679f6e00004341bb1ac00041ebf7fc00004106b430c000427ffff2000040c400c6c000412725700000417cdaacc000404fd35e00004226768ac00040b3678c000042ef8b80c00041fe3302000042b21316c0004078b46000004177c6bcc0004033c5ee00004371c59ac00042fd8d7c0000421285b0c00043533472000042574e46c000432a68f0000043cdff2cc000430c1cde00004211490ac000435f800c0000402c4e00c000421cf382000040333096c0004126f3e00000428d863cc000416e886e0000430a6c1ac000412fa4fc000041497f30c000403138f200004395a3c6c00041d27e70000040c585acc00041b0465e0000419d5f8ac000430c788c000040a82480c000414234020000434b6416c00043d74d60000040c7efbcc000407bdaee000040a5429ac000431bd27c0000430a4eb0c00042ee6b720000431acd46c000433017f000004244a02cc00041a725de0000402e080ac000434e270c0000415b4100c00041c42082000040a86b96c000424f92e00000416d433cc00041d6a36e0000438c671ac00042c3ebfc000043957030c000430f5bf2000043a834c6c00040a5d970000040168eacc00042ea675e000040b8828ac00040e1938c0000419f8f80c00041be0702000041fb4716c00041412860000043ee3abcc00040be59ee0000416ab19ac00043d7897c000041ee59b0c0004313c872000042c01a46c00042d6bcf0000042a08b2cc000432838de000041359d0ac00041fc4c0c000043d07200c0004229a7820000437b4496c000428457e00000418fa23cc000402eec6e00004263281ac00042ca50fc000042955b30c00042ead4f20000405c6fc6c0004190aa70000043d739acc0004085125e000041e1638ac0004152e48c000042502880c000439b7002000042a38016c00041daf9600000419403bcc00040dceeee000041370e9ac00041876e7c000043e762b0c000405f1f720000427b8146c00040f82bf00000438dcc2cc000433621de0000422fe40ac000420ac30c00004164f500c00041d98482000041ee2f96c000406a1ee00000401fc73cc0004196ef6e000043728b1ac000422347fc000043164430c00043d46ff20000426330c6c000409eb570000041a80aacc0004077835e000041a5c68ac0004392778c00004249fb80c000413a6302000041104316c00042e2a4600000432156bcc00042ac15ee0000410cb59ac00041fedd7c00004121b5b0c00043d304720000421a5e46c000435338f0000041924f2cc00043e50cde00004133d90ac00041ef900c000042501e00c00040816382000042e7e096c0004015a3e00000424f963cc0004055186e00004139fc1ac00042bf74fc0000415d4f30c000413fe8f2000040f933c6c00042306e700000429c35acc000410bd65e000041d32f8ac0004030e88c000040b5b480c000422ea402000040427416c000425ffd600000426bffbcc00043136aee000041e5529ac0004103827c000042f57eb0c0004336db72000042871d46c000425787f0000042aa302cc0004045d5de0000429bd80ac000412ff70c000042577100c00042829082000042e8fb96c00042f402e000004224f33cc0004286536e000042dfb71ac0004030fbfc00004141a030c00042d14bf200004003a4c6c00040f26970000040fadeacc00040d3f75e00004030128ac000430be38c000043923f80c0004019f7020000430af716c00040173860000043436abcc00043aca9ee000042be219ac0004160197c0000410849b0c00040bab872000043514a46c000439fecf0000040f9db2cc000429708de000040186d0ac000423e9c0c000041f84200c0004239778200004098f496c000413cc7e000004192f23cc00042409c6e000042d0981ac000425ec0fc000041842b30c00041d064f2000041361fc6c000417c5a70000040fce9acc000414b025e0000407d938ac0004216f48c000041083880c0004000000200004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 34 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 34 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 34 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 34 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 34 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 34 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 34 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 34 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 34 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 34 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (branch (a := 7) (p := 64)
                (tape_leaf tape sound 34 7 128 16 (by decide) (by decide +kernel))
                (branch (a := 71) (p := 128)
                  (tape_leaf tape sound 34 71 256 19 (by decide) (by decide +kernel))
                  (branch (a := 199) (p := 256)
                    (tape_leaf tape sound 34 199 512 20 (by decide) (by decide +kernel))
                    (branch (a := 455) (p := 512)
                      (branch (a := 455) (p := 1024)
                        (branch (a := 455) (p := 2048)
                          (branch (a := 455) (p := 4096)
                            (tape_leaf tape sound 34 455 8192 28 (by decide) (by decide +kernel))
                            (branch (a := 4551) (p := 8192)
                              (tape_leaf tape sound 34 4551 16384 30 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 34 12743 16384 32 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 34 2503 4096 26 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 34 1479 2048 25 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 34 967 1024 22 (by decide) (by decide +kernel))))))
              (branch (a := 39) (p := 64)
                (tape_leaf tape sound 34 39 128 16 (by decide) (by decide +kernel))
                (branch (a := 103) (p := 128)
                  (tape_leaf tape sound 34 103 256 19 (by decide) (by decide +kernel))
                  (branch (a := 231) (p := 256)
                    (tape_leaf tape sound 34 231 512 20 (by decide) (by decide +kernel))
                    (branch (a := 487) (p := 512)
                      (tape_leaf tape sound 34 487 1024 22 (by decide) (by decide +kernel))
                      (branch (a := 999) (p := 1024)
                        (branch (a := 999) (p := 2048)
                          (tape_leaf tape sound 34 999 4096 27 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 34 3047 4096 26 (by decide) (by decide +kernel)))
                        (branch (a := 2023) (p := 2048)
                          (branch (a := 2023) (p := 4096)
                            (tape_leaf tape sound 34 2023 8192 28 (by decide) (by decide +kernel))
                            (branch (a := 6119) (p := 8192)
                              (tape_leaf tape sound 34 6119 16384 30 (by decide) (by decide +kernel))
                              (branch (a := 14311) (p := 16384)
                                (tape_leaf tape sound 34 14311 32768 34 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 34 30695 32768 33 (by decide) (by decide +kernel)))))
                          (tape_leaf tape sound 34 4071 4096 26 (by decide) (by decide +kernel)))))))))
            (branch (a := 23) (p := 32)
              (branch (a := 23) (p := 64)
                (tape_leaf tape sound 34 23 128 16 (by decide) (by decide +kernel))
                (tape_leaf tape sound 34 87 128 18 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 34 55 64 13 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 34 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤34 ∧ gstep (tr (row n 524289)) (cut n+d)=false :=
  finish (q := 524289) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(34+1) = (524289 : Nat) % 2^(34+1)) :
    ∃ d, d≤34 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x19
