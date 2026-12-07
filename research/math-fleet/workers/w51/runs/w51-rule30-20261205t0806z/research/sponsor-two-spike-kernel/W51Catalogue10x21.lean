module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x21
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2098176, 112, 512, 0x1819080100039fd7612cc40345c83526b000d763711314005da8e0068000d5acb7554401efe86dbf300128bf49e7940021e16ec9000269935e64c403a82e73beb000a5cbf87b14015602b7fe8001a2486f3d4400d8ebd0b73001d8e5c5ef940301c026b10000f0d7a09cc40212bcb7d6b0002e68f8e314032d2eb15680005e251905440146810a2f3002adadc4979403a68341390002e3216a94c4039a71d90eb0038e0ed88b140320fd992e8002775b4ead4402c4822e273002f8374c1f94009a87ef4100016c09996cc403afed7d66b000769b1f5314033357eac68000f243b3954401c5b58d7f30010835a5a79400e740a40900004ea17824c400a83f1e7eb00233567bbb140347a7c8be8003da036cfd440364943f773002a208fd2f9401f9f21071000312d57cdcc403ff38e316b003870a252314034f3f37168001335fb6c54403a25add6f3000e4d7725794038a2d20f900035aa02754c400ae52f1ceb002c2094e4b1400df913c6e800367db10ed4400bac8f0e73002908ad8df9401b995ed0100038a8de62cc40282b2b826b002adb4ba131400a3ee3d0680036505e85544036025dabf30013162b6e7940095f8e7c90001973c0564c402cc9c16beb002af126f7b1402cd659efe80016d07ea3d4400497a0fb73000145434ef94015c93dfb100011afa1f9cc4039b8c86d6b0030afac7e31403ef51c0568003b439cc0544029bd8d72f3003b457979794017767343900030619c994c4014643940eb0014721778b14023da10c2e80039aac73ad44015e70ef27300315a6011f94039f16f8410002ccf4266cc403492a8066b001857f8c531400325753c680026727409544008678507f30035347d6a79402555307090000dc11d324c401ca0fbb7eb000c30954bb14033654c3be8001f758cffd440000e72c773003d0314c2f9401a9490b710000bc6631dcc4027b765416b0018522ce231402271a78168002da5ffbc54400d360146f30029f47975794026e7435f90003368cd054c4013808ccceb003569d7b4b14021f7c8b6e8001ee2e81ed4403dc78d1e7300223e2d9df94008865ec0100002cf53d2cc403e9125926b0039cbe8d1314023fbb3c068000e3dbf35544007c4451bf300189cf6de7940081965ac9000129f27264c403954f0fbeb0025e77e47b14016fa1bbfe8003d38a3b3d440060e944b73003b3a7a1ef94025749bab100009e7e949cc40107de13d6b002746004e314029db385568002e8bf7d0544006115fe2f300292dd009794011590a539000025777694c4035e18950eb003ef090c8b14006e9ee52e800172c1b2ad44009b8ec22730005a33701f940328bf1341000190ffb56cc401c5e82966b0008b577b531403e4318ec680003f0117954402e428497f3003e0b711a7940020bc10090002bb65fc24c4031db4527eb003790dbfbb1403319fa4be800251f2a0fd44009a63b3773001b252892f9400d6544c710000bf5b20dcc40375a39f16b001967c192314033b2e0316800093eabac544029df3396f300124c9be57940198e7c4f900019d216b54c4014fdf3dceb003a09e7a4b140256dcc06e80032b5ffced4400a965d4e7300110486cdf94027644210100006ee24a2cc401f065b426b001b0315e1314024e6c09068002b6bdfc554400110846bf30004280bae79402867a3bc9000302a4e164c4031fd632beb001c772037b140084044afe800154914e3d4402356b9bb7300093f1f8ef9403902873b10003702d639cc40087326ad6b000642a8be314010cab445680023994a0054400499d1b2f3001c746b3979400838700390000a99ea594c4003053100eb0010270ab8b1402d0ad402e8002a7e777ad4403ef481b273001f187951f94035ecca4410001103d926cc400f4eb2466b0026f00685314006e36f7c68003b1508c9544020ae1e47f3002006082a7940365dc5b0900003bb2a724c4008c42577eb001f8be40bb1401e991e7be8002d92e03fd440112cc80773002b1fdb02f94025d7dff71000353fdeddcc401ff40a016b0024ca65a231400db3e741680036f27c7c544010ad0506f30034f5f8b5794021392a9f900022ca2dc54c40167ea58ceb001f63def4b1402c44c4f6e8002f501dded4401947d2de730034c9215df9403b003f8010000ad86912cc40119454526b003f67101131401481af0068003e15ee7554403ebf7fdbf300299a8b9e7940270b85ec90002484b4e64c402a03963beb002962bc87b14021146a7fe8002aa3d5f3d440130fa80b730005b1ed5ef9403ed65b6b10001e070f09cc402d5f427d6b0039a3708e314015597c1568003108709054402b6b4da2f3001ba485497940098671139000362ff3a94c4039f69e90eb00342c8488b14029d01292e8000e7ffbead44021344be2730024e589c1f9403a6c6df410000aedf096cc40078758d66b000aac7ef531403fca1fac680036e9063954402a66b3d7f30031a1715a794010d40740900010853c824c400c2434e7eb00081dcebbb14023e74b8be8002c2c1bcfd4401dd298f773001135e0d2f9403cbdf8071000146f1ccdcc4026a41d316b0017a9095231403cec8071680025d0706c544030e34ad6f300379da225794034b9010f90003aa75d754c40367f081ceb001b45a5e4b1400a5f0ec6e8001939e60ed4400533be0e730035912a8df94000cea7d010001e718f62cc401ee54e826b0017bf9ea1314015113ed068001e4e8b8554403dfdacabf3002175726e7940125e7d7c90002e23df564c40016d466beb001d9fc9f7b140042c50efe8000bccaba3d440075163fb73003403684ef9402fcb3cfb1000221640f9cc4008fc416d6b002f83937e314020917905680005c003c0544021bf3672f300363ade79794011a19243900000e8e9994c4012d48840eb0037ab1c78b1401a389bc2e80035a6963ad4401ce4e1f2730033882111f9402f96e68410000d1eeb66cc4006b155066b003e6e1bc531401eb8343c68001e4c9709544019a2b807f3002c3b286a79400a2aa3709000177ba8324c400dbefcb7eb000596964bb1403fb4733be8003b162bffd4402822b3c773000d5819c2f9403debc9b710000678761dcc402e9906416b002481bfe231403112c48168001d19a0bc54401f0bee46f300331e9e7579400572fa5f90001a736a054c40248311cceb003a1fa4b4b1400bea29b6e8000eb97f1ed4400f537e1e730037678e9df94001cb87c01000158f00d2cc4036b35a926b003e2705d131401b97e6c068001fddb835544020ccb61bf300237997de79401c496aac90002bc988264c4005ed93fbeb0023fdaf47b1403ec026bfe8003fcab8b3d44007f14b4b7300022ecb1ef9400e3d6aab10002d89b249cc402ed52e3d6b000927f74e3140318a6f5568002df194d054401b511ce2f3001ebe7d0979403aa3495390000a87f6694c400a5eee50eb000900b1c8b1401be02352e80038e1e62ad4401a401b2273001d684a01f9400185ec3410001c1cb056cc401dad17966b00294bd4b5314007de59ec6800191fec79544024a68797f3001a0c4c1a794007a2400090003d5548c24c4036aa1427eb002eacecfbb1402bfcb14be8000ffdc30fd440282b6c37730038ae7792f940210cf3c710000d08e50dcc4039473af16b001c9dcc92314030df1b316800056f6aac5440006fe296f3000142c2e579401572174f90002c0953b54c40022102dceb000f6db0a4b140211d2f06e8003b3384ced440267ce84e73001f4343cdf9400dbde910100023de97a2cc403daffe426b002f4016e131403d303b9068001b1840c5544038c7056bf300274a38ae79402c1838bc900029ec6b164c402606742beb003eab6937b1402bfdebafe80029a9d9e3d4402f545ebb73000b93f88ef9401f1afe3b10002a279139cc40018649ad6b002ea7e5be31400b3a894568003ab8630054403032deb2f3000a737a397940395981039000212573594c403f79f200eb001fde33b8b14036e16b02e8001077b07ad440385368b273001a8c6051f940078da14410000916fc26cc400e2ecb466b003bc56b8531403f5b8c7c68003f2563c954403d1bd547f30018e1c72a794036bf2eb090000903a7724c4025895877eb000ef58f0bb1400d26177be80031f5f93fd4402143450773003e03f402f9400cfb0af710000865ffddcc401f1b19016b0019f1dca231401a9d5c4168001e5d3d7c5440186d6e06f3000ac3e3b579402c893d9f90000679d6c54c400f656c8ceb00214a21f4b1403a8013f6e800015ea6ded44030f5d5de730021408a5df940000000801000⟩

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
                  (branch (a := 72) (p := 256)
                    (tape_leaf tape sound 25 72 512 14 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (branch (a := 328) (p := 1024)
                        (tape_leaf tape sound 25 328 2048 18 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 25 1352 2048 19 (by decide) (by decide +kernel)))
                      (branch (a := 840) (p := 1024)
                        (branch (a := 840) (p := 2048)
                          (branch (a := 840) (p := 4096)
                            (tape_leaf tape sound 25 840 8192 23 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 4936 8192 23 (by decide) (by decide +kernel)))
                          (branch (a := 2888) (p := 4096)
                            (tape_leaf tape sound 25 2888 8192 25 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 6984 8192 22 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 25 1864 2048 19 (by decide) (by decide +kernel)))))
                  (tape_leaf tape sound 25 200 256 13 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 25 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (branch (a := 104) (p := 1024)
                        (branch (a := 104) (p := 2048)
                          (branch (a := 104) (p := 4096)
                            (tape_leaf tape sound 25 104 8192 23 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 4200 8192 22 (by decide) (by decide +kernel)))
                          (branch (a := 2152) (p := 4096)
                            (tape_leaf tape sound 25 2152 8192 24 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 6248 8192 25 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 25 1128 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 25 616 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 25 360 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 25 232 256 13 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤25 ∧ gstep (tr (row n 2098176)) (cut n+d)=false :=
  finish (q := 2098176) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(25+1) = (2098176 : Nat) % 2^(25+1)) :
    ∃ d, d≤25 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x21
