module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x13
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨9216, 112, 512, 0x3f0ed00090003f0a38c24c402d8c4427eb0008027cfbb140356d014be8002c40130fd44036b97c3773002e9be792f940316043c7100036b2750dcc400c714af16b001dd6bc923140292e6b31680019967aac544021227296f3003e0872e5794026f5074f900037e4a3b54c401e52f2dceb00085940a4b14037a8bf06e8000456d4ced44037eb384e73001b7153cdf9403d6df9101000185ae7a2cc401d9f2e426b0024f5a6e13140386b6b90680003dd10c554402548756bf3001f00a8ae794004cb48bc900016db1b164c402df2c42beb001d975937b14022b9fbafe8001a5069e3d440255baebb730009d2888ef9402abe4e3b100019ea6139cc40397db9ad6b0016ae35be31403612b9456800274f7300544010ef4eb2f3001f792a3979403890910390002b9e03594c40355d8200eb00057763b8b14026af3b02e8002d0b007ad44004ad18b2730021f4f051f9400e1ed144100009adec26cc4009ccfb466b0000ce1b85314027ca5c7c68000639d3c9544002b9c547f3003670572a7940318efeb09000240ff7724c4003de6877eb002e9adf0bb14009ba277be800284ee93fd44013a4950773000e4e4402f94024ab7af710002617afddcc403ad1a9016b0039c5aca2314002150c41680009d46d7c5440070ebe06f3001f0f33b57940091acd9f900022f7e6c54c40282e5c8ceb002644d1f4b140316943f6e80029c8d6ded4403c2fc5de73002d03fa5df94012b3d08010000d493612cc400a4543526b00294cf711314022fcce00680000c00b75544007cd46dbf3000ee2349e79402a85d6ec90002d9e75e64c402521273beb00197bff87b140208feb7fe80015e1c6f3d4402627fd0b7300357f9c5ef940379e426b100037acba09cc4006a40b7d6b0038814f8e31400fbb2b156800132f119054403fa1d0a2f3000db89c49794001a874139000383656a94c402af85d90eb002782ad88b14014581992e8001ac6f4ead44000be62e2730006cab4c1f9403e023ef410003d895996cc4006a797d66b00372471f53140092d3eac680022747b395440346798d7f3002faf1a5a79402cc14a4090001c0657824c401df2b1e7eb00153727bbb1401fb3bc8be800373376cfd4400dcd83f77300087a4fd2f94029f3e10710001cad97cdcc403c72ce316b001a3be252314022eab371680007b53b6c544018546dd6f30003e5372579403cd8120f90001186c2754c401b176f1ceb00223d54e4b140309f53c6e80023d9f10ed44016adcf0e73003b45ed8df94023d11ed010001e829e62cc4008b5eb826b0032e28ba13140017e23d06800219f9e8554403bad1dabf3002fa1eb6e79403feb4e7c9000370f00564c400c2e816beb00176166f7b1402e9899efe8002fcb3ea3d4402d8d60fb730002b1834ef9403d387dfb10001473e1f9cc4018cd886d6b000e806c7e3140133b5c0568003ea35cc05440342e4d72f3002f1e397979400012334390003b4d5c994c401fbc7940eb000c33d778b140241350c2e8001c27873ad440233fcef2730008c1a011f94022e82f84100039bc0266cc4027a5e8066b002a4938c53140105f353c6800254bb40954402942c507f30019193d6a79401161f07090003c3d5d324c402d03bbb7eb002903554bb140054a8c3be80001734cffd440314832c773002e8754c2f9402e4350b710003b5d231dcc401ba725416b002cf66ce23140122067816800164bbfbc54401cc34146f3001156397579400e36035f9000375f0d054c400f35cccceb00181017b4b140337508b6e8001691a81ed4402e0ecd1e730000cfed9df9402f8d1ec010003c3c13d2cc402ce765926b0011db28d13140213e73c068003398ff3554402890051bf3003674b6de79400845a5ac9000124fe7264c40315c30fbeb0024b1be47b140025c5bbfe800192c63b3d4402575d44b730031cfba1ef9402d83dbab10001c69a949cc403dd1213d6b002833404e314021f2f855680000af37d054400d3f9fe2f30018dd900979401ccaca53900008f8b7694c402081c950eb002244d0c8b14015beae52e800284d5b2ad4401399ac22730029a1f701f9401751b1341000287e3b56cc4005a3c2966b00139d37b531400bb5d8ec6800296bd17954403bb34497f3001782311a7940280d810090003f159fc24c4037ae0527eb0018c59bfbb1401d50ba4be80035c56a0fd4401582fb377300296b6892f940013084c710001d1b720dcc402076f9f16b00287881923140025c203168002b636bac544030627396f3003b495be579401be3bc4f900005f6d6b54c402df933dceb000c8c27a4b14039b48c06e80037c63fced440108a1d4e73000a9b46cdf9401cec82101000385264a2cc40046d9b426b003ab9d5e131403bdf80906800386f9fc554400ce0c46bf300082acbae794021d563bc90001c548e164c4012f7a32beb0013e96037b1403ecb84afe800083ad4e3d4400bcef9bb7300280e5f8ef9400e01c73b10001dfd1639cc402ef466ad6b00178ce8be31402e217445680003338a005440355a91b2f300241d2b3979402837b00390002e8a2a594c401cdb7100eb0037db4ab8b14032341402e80023f0377ad4403ea341b273001b6ab951f94022b50a44100028421926cc40288972466b00075c468531403b0e2f7c68001cf048c9544005cbde47f3002af7c82a79402ffe05b090001ee3ea724c40372ce577eb0027b0a40bb140043dde7be800244da03fd440019f880773003ced1b02f94023871ff7100029bd1eddcc4018c84a016b003a27a5a2314030d92741680030edbc7c544011c94506f30026a538b579403d566a9f900028fe6dc54c4000db658ceb0024ef1ef4b140245504f6e8001c0c5dded44012ac12de73002502615df9400b78ff8010003c1a2912cc402f2914526b0010e45011314029446f006800252bae7554401ababfdbf3002cb94b9e79402002c5ec90001844f4e64c401cc1d63beb000ef17c87b1401c802a7fe80039f395f3d440165ae80b73001ec8ad5ef94016cb1b6b10003251cf09cc40229d827d6b001174308e31400ea0bc1568001161b090544038190da2f300157fc549794010903113900001ed33a94c4005a1de90eb0027f6c488b14016625292e80016a23bead440092a0be27300316249c1f9402788adf410003d373096cc40258818d66b00099a3ef5314036ab5fac6800166bc63954402965f3d7f3002f4cb15a79403a014740900038647c824c4026e374e7eb001a150ebbb140147f0b8be80022d1dbcfd4403de6d8f7730006b7a0d2f940060b380710003e1a5ccdcc400f69dd316b00085d495231403c97c071680026c0306c5440096e8ad6f3000bc9e2257940181bc10f90001df79d754c401c4fc81ceb002777e5e4b14023e0cec6e800386ea60ed4402ebafe0e73000e2fea8df940058667d010001d854f62cc4027f88e826b000850dea131402641fed068000df9cb8554403052ecabf3001a0b326e794012363d7c900019bc1f564c4009d8866beb001b7789f7b140374210efe80038556ba3d440077ca3fb7300139d284ef94020987cfb1000043880f9cc400dac016d6b0012a5d37e31400cad3905680031ce43c0544026817672f300275c1e79794030e5524390001720a9994c4011514840eb001b5e5c78b1401c8a5bc2e80000e3d63ad440282ea1f2730030e96111f94027b32684100032a12b66cc40348b15066b002e39dbc531400a8c743c68000c4f570954401c13f807f3003a5c686a7940057ee3709000166e68324c400ead3cb7eb002273564bb1402526333be800319cebffd4401ccff3c773000481d9c2f9403ccc89b7100010feb61dcc400a7446416b001efd7fe2314010c104816800347ce0bc54401118ae46f300370d5e757940325fba5f90000fdcaa054c401f8ed1cceb00149fe4b4b140150269b6e8000739bf1ed4403735be1e73000bfb4e9df9402b71c7c0100002adc0d2cc401c131a926b002eff45d13140179a26c06800338a783554403054f61bf3001b8b57de79402f342aac90001921c8264c4020e4d3fbeb0030e46f47b14036cce6bfe8002db8f8b3d44032938b4b73000f298b1ef9402d7caaab10000d4af249cc400476ee3d6b000659b74e314025fc2f5568001298d4d054403b9e5ce2f3001302bd09794009ca09539000203336694c40141eae50eb00121f71c8b140015b6352e80038c6262ad44035c3db2273002ff48a01f9402979ac341000047b7056cc4000b157966b001ba214b5314034a819ec68002a06ac7954400c6d4797f3000c630c1a7940000000009000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 25 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 25 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 25 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 25 72 256 13 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 25 200 512 14 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (tape_leaf tape sound 25 456 2048 19 (by decide) (by decide +kernel))
                        (branch (a := 1480) (p := 2048)
                          (branch (a := 1480) (p := 4096)
                            (tape_leaf tape sound 25 1480 8192 25 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 5576 8192 22 (by decide) (by decide +kernel)))
                          (branch (a := 3528) (p := 4096)
                            (tape_leaf tape sound 25 3528 8192 23 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 7624 8192 23 (by decide) (by decide +kernel)))))
                      (branch (a := 968) (p := 1024)
                        (tape_leaf tape sound 25 968 2048 18 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 25 1992 2048 19 (by decide) (by decide +kernel)))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 25 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 25 104 256 13 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (branch (a := 232) (p := 512)
                      (tape_leaf tape sound 25 232 1024 17 (by decide) (by decide +kernel))
                      (branch (a := 744) (p := 1024)
                        (branch (a := 744) (p := 2048)
                          (branch (a := 744) (p := 4096)
                            (tape_leaf tape sound 25 744 8192 24 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 4840 8192 25 (by decide) (by decide +kernel)))
                          (branch (a := 2792) (p := 4096)
                            (tape_leaf tape sound 25 2792 8192 22 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 6888 8192 23 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 25 1768 2048 18 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 25 488 512 15 (by decide) (by decide +kernel))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 25 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 25 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 25 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 25 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 25 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 25 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 25 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 25 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 25 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 25 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 25 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 25 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤25 ∧ gstep (tr (row n 9216)) (cut n+d)=false :=
  finish (q := 9216) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(25+1) = (9216 : Nat) % 2^(25+1)) :
    ∃ d, d≤25 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x13
