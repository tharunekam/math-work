module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x24
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨16781312, 224, 512, 0x19ae040040002400a6b1db003bc90a02d800235ef8cda3003828892c00002140ac601b0017d37a7798000b8db172e300152b2fddc0003c7f28b85b00297b5bd3580036b5484b230015cad7cf8000296cb1e79b00335ce6561800038c6caa6300348095ee4000023f285bdb001a309e28d8002cd56607a3000888237e000036f15cb21b003224278598003d3208f0e300294a723bc000006dc9965b0026474a8158000e9d49a12300204d026180003a8a3d859b000b3958a018000e7d73fc630024d60a90400014944d21db001e66b7f2d8002598225da300216f99dc00000dba39f01b00354556e798000e8c0462e3003ff6dfedc0001de7dfa85b0007bfa36358002b41281b23003a797aff800000bc56379b0006cbca8618002ced0d5a6300319c7bfe400001c862cbdb002e4a0418d80002af42b7a300234758ae00002256c4c21b0010793755980015f69420e3001f884e6bc0001b4221c65b00164892d1580007851d9123003b2eb8f1800024b5f1759b003f52cd70180021d2ba2c63003fb4226040001f923d51db000986d662d800029574eda3000f2f028c0000377124801b0020bbf4d798003a33b552e300239facbdc00020e040d85b002413b4b358002eb7076b23001053bdaf80002d812ec79b001188dcb6180011dcdc0a6300199ba28e4000358038fbdb001a9e5dc8d80028121e27a3000ca3911e00000a8e9a121b00031b1be598001805bf90e300269fb79bc0003258c9765b001a81352158002f14a6c1230013400c018000135190a59b00098005c018002a1241dc630039f7a2704000178ffd41db0022a5da12d8002b6344fda300235e8a7c000004e9e9901b0006f774c79800362209c2e3001a1e3d0dc00018bce1c85b003b51e98358002ba188bb230018a3009f80002ab01a979b00185b83e6180005f5f07a630016244b1e4000347f156bdb0011e79078d80038023397a300022ad3ce000002fa59621b00393a34b5980030dc10c0e300144fd4cbc0002c9129a65b002ea39ff15800377192f123003c44131180000c23c9d59b0001b60090180035180a0c63002c28ca8040003bf6cd31db001e98a082d8003929a84da30032bfbdac00002949e5e01b002214d9f79800236248f2e3001d2aff5dc00030df58385b00003b145358002b89b9cb230017c8be4f800003d389679b0018505dd618000067f12a63001627f16e40003cc43bdbdb0026bfeda8d8002b644287a30016ce9efe00001d3799321b0034af500598000bcfde70e300030d20bbc000235450165b00324aa50158001f51ea21230039b6f8e1800038d938059b002dd1a4201800073d477c6300225ce0104000339ddca1db000ac2f172d8000dd075dda3003b29a65c00003a3ec1701b000afa0467980011dbf2e2e300264bc86dc0002ea7f4285b00205278e358000899d99b23002e19717f80003bc50fb79b0007927a0618000a70f9da6300326b5f7e400002dd9d4bdb002368fa98d8002bee4a37a3002593472e000003316b421b002e367dd598002d1ad4a0e3003a3820ebc00033d5b6465b0010b35c515800143c3711230012742e718000270aacf59b003bda05f018003767b8ac63002d605ce040002964ecd1db0015465ce2d80009bcc16da3002a06790c00003683d9001b0031c6bb5798000925a2d2e30007f5573dc00005cc07585b0025473233580002c003eb2300273c452f800008c696479b0030d9f736180025eb428a6300297db50e40003494727bdb0035731748d800101f34a7a30038b5439e0000026248921b0012c4fd6598003f0af710e30031f89b1bc00030b300f65b002b9abfa1580009e6564123002bc5f58180000f7762259b001d471240180018ed0c5c6300279ae0f0400035e7c0c1db002985cc92d800393c787da3002d3e56fc00003d1e6d101b0025fd984798003523a542e3003703798dc000027989485b0000d53103580025360c3b23000af1ee1f800026375b179b0028abaf66180039ff65fa63001d583e9e400004f2d5ebdb00386359f8d80025639d17a30027b8c14e000004e669e21b00386e0335980039d2b440e30023a7a64bc00038643e265b0035e3c87158002b54d37123003e86c091800001fec5559b002cdc5110180037bac18c630022c30a00400027cf04b1db0006c24402d800289a76cda30014dff32c00003c1a3e601b001f363477980030614f72e3000ba191ddc000296586b85b003faaadd358003e771e4b23002acb21cf80001f11f7e79b001bd9185618002c047eaa63000b2b47ee4000066f7e5bdb0029caa428d8001b7ae807a3000094b97e00000f0c6eb21b00089b95859800071796f0e3000b49e03bc0003454cb965b0015ed7081580009bd03a123000fc04461800019457b859b00218122a01800137021fc630016341c90400037917f21db00186719f2d8002d99745da3003a4d5fdc00002a416ff01b000d51ace7980030c8fe62e300367e51edc000364259a85b000725e563580013482a1b230016713cff8000282d60379b003bac5486180019a7d35a63001dbf99fe40003c3e8ccbdb000d0b2218d8001af3a4b7a30005f51aae000022772ac21b003b994d5598003d377e20e3001119146bc000258d0bc65b002a1de4d158003d2e6b9123002d7a5af1800029eb27759b00147f23701800247f502c6300170fd86040003f425751db00192b0c62d8002a7b06eda3000d6ed08c00003945fe801b001104a6d798003639e352e300135ca6bdc0001d4106d85b000402dab358002c83fd6b2300211b87af80001fec68c79b002f4a4ab618002c88020a630007d0c48e400036a2f2fbdb0004d8cfc8d8001f2a6427a30026a4ab1e00001c1568121b0038501de59800397a5590e3000ceda59bc0001309f7765b001f3bc72158000634d8c12300265bee01800011fc6ea59b0002099fc0180027d1efdc63001f3e207040001a0e9f41db0030588012d80032ad3efda30002e5807c0000010ea7901b003725e6c7980024c12bc2e3001a99ef0dc00035a85fc85b0025cdbb8358003744dabb23003e4b3a9f8000082e58979b000a19e5e61800295c227a63002c6d911e40001418bb6bdb00246f8278d8001de19597a3000b7591ce000027e453621b002e71a2b598002d69e6c0e300185486cbc0002372c3a65b0033e9c1f158003bf1f0f1230021d8511180000d5233d59b001c894290180039a8840c63000452d88040002f3aef31db00316c3282d800286f1a4da3002f937bac000014d203e01b001b4eabf798000e411ef2e300311cf95dc00013e70a385b0021a1f653580028b4c3cb230025a8644f8000309933679b000596fbd618003735172a63003d69e76e40001aaa01dbdb00085bd7a8d8002d2f8c87a3000ad8dcfe000037066f321b00206ff205980007d6bc70e30005b6aebbc0001d545a165b0012621f01580024b7b421230023ac62e1800035fd6e059b000f9c522018000dd2c97c630007fe861040001a0c06a1db002f0fd372d8002d7d57dda3001abb045c00003bf68b701b000921a2679800170110e2e30038c4566dc000228b96285b003b9092e358002ac21f9b230019c4d37f80001af1f9b79b00025fd0061800372c9bda630024a6ad7e4000310d774bdb000ce5e898d8002eb6a837a30014cc812e000019c6c9421b00134587d598003d3f0aa0e300253362ebc0001086f4465b00293b9e51580034b0f91123002d920071800025c976f59b00112623f0180006771aac6300204ad2e040003c6dded1db00347aeae2d80035df076da3002b647b0c00002a0e5b001b003f2a415798002f1704d2e300353c593dc000270285585b00230da03358003af401eb230002b8a72f80002afa3c479b000bfab53618002895008a63000e3dfb0e40001252647bdb002b1bcd48d8000e4adaa7a3003903299e0000286ece921b0026aad76598003303c110e30013c57d1bc0001a232af65b001b9c71a1580029319c41230012c2df81800028f690259b00297b7440180022d5165c63002f83baf04000079c0ac1db000be0aa92d80005111e7da3000ae0b4fc000027017b101b0026e9124798000c51ef42e30012bd978dc0000cb5cb485b0036f84703580010df563b23003cdb8c1f800008b529179b00150dd166180004e41bfa63002c0f589e40003eaed7ebdb0020b647f8d8001feed317a3002f2bcf4e000030ad7fe21b0007b059359800133cde40e300279ec44bc0003efdc8265b002da2667158001399497123003e9b32918000112aff559b003668631018000141c78c6300000004004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 30 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 30 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 30 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 30 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 30 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 30 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 30 4552 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 30 12744 16384 29 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 30 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 30 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 30 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 30 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 30 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 30 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 30 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 30 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 30 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 30 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 30 6120 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 30 14312 16384 30 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 30 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 30 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 30 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 30 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 30 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 30 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 30 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 30 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 30 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 30 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 30 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 30 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 30 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤30 ∧ gstep (tr (row n 16781312)) (cut n+d)=false :=
  finish (q := 16781312) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(30+1) = (16781312 : Nat) % 2^(30+1)) :
    ∃ d, d≤30 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x24
