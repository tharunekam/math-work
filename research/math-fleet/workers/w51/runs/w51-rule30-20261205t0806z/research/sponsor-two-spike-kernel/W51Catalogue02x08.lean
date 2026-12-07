module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x08
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨260, 448, 512, 0x2dc58000041039aec6a38c103b90bb5a8410245293a40c103b8d8d7604103f8f45e18c103f2b3738841027820a160c10086c3550041021c124f38c101c16faca84102a4c9cf40c102d25a14604100f48e8f18c1024605d28841039f6f3c60c103caee8e004100fcfa2438c101effde7a84102fb3b5040c100b0c391604100195bf818c1014736b5884103368a6760c100687a23004102adc68138c1025bbad6a841015d1a6540c1037cc82a60410327679118c1031ec934884100e0552a60c10185ccb800410093f17238c10198f36da84102e1df2240c100d806ff604100baa1d618c1019026ab884101c54d0960c10387acad0041027b4b1738c103899324a841008a75c740c10125bb8c6041013d603718c103f1b45a884102d536d460c101cb2fa6004102d845dc38c10061072fa841007946a840c1010870f960410268cb1018c10239676d8841008d195f60c1017ca10b004103f2e07938c10301348ea84100b85f4d40c1032ec33260410051366918c10275781c884100ca391260c101325f20004100b0b9ca38c100f72a15a8410264ff5a40c101f6a6f76041015089fe18c103dd72538841017563c160c101bb3d7500410263e12f38c10300e44ca84103f8762f40c1022b92b4604100ee8aaf18c1002ce432884102f4941c60c1034588ae00410260714438c100339a07a8410141a47040c1037185b160410389af9818c103f4c655884101f67f0760c103850a83004101be13a138c1020adf76a841005675c540c101f4eb4a604100c00d3118c103380c948841028f2d0a60c1014e24d800410110465238c101648ccda84103e9060240c102664ddf604103ecc27618c102bc1b0b884102ab3ea960c101d7f48d0041003a69f738c1000a06c4a841004e85a740c1006d6a6c604102ad905718c1016c9c3a88410219d67460c101d971460041033bf97c38c100cefacfa84102b8770840c10115fd1960410203cd7018c1018c834d884101bfecbf60c100a6932b0041004d481938c100b09d2ea84100a9342d40c10336f4d26041015f378918c1006addfc8841035ed27260c10071d980004102a1eaea38c102882735a84100736dba40c103abe457604100c34ade18c101556bf3884103f13b2160c101521ad50041014f92cf38c103471c2ca8410111534f40c102cdfb946041031a2b0f18c10084df528841001734bc60c1005ae30e0041021f0ca438c102c2ae67a841010a42d040c1034e371160410195167818c103844735884100cfd2e760c1037d91a30041006c2d0138c102c11b56a841038b15e540c1014cefaa6041014ffd1118c102eb3ab4884101749eaa60c100600a38004103cbf3f238c102bd52eda841020833a240c1023bae7f604101874e5618c1022fd12b8841026ee18960c100434a2d004101eaa89738c100bca1a4a841036a954740c102163e0c604103d46fb718c103ae55da88410309a85460c10042612600410397995c38c1001236afa84102733c2840c102f0e479604100f5e29018c1004750ed884101b1d1df60c10337448b00410089cdf938c100d5490ea84103ec8ccd40c1033845b26041021b3fe918c10073499c88410303179260c10048a3a0004102c49c4a38c102177295a841014177da40c102c07b77604103d3857e18c102a0a2d388410366674160c101a08bf5004102383caf38c100b15ecca8410355adaf40c101710634604103a3612f18c1025399b2884103ebf39c60c1037cd52e00410211aac438c103740487a841029c85f040c1028cb0316041002fa01818c10097b6d58841010a3a8760c102ff29030041030e852138c1009a72f6a84103d6714540c1005f15ca60410277aeb118c10363131488410124d18a60c10001bb58004102ccacd238c10281c04da84102cb898240c10307c95f604103d3aef618c103ca7c8b884101422c2960c102a2810d00410102747738c100f75344a84103acfa2740c103b2adec6041036c0dd718c102c560ba88410005daf460c102c8d1c6004103adc6fc38c1001edf4fa8410287d68840c10221da99604101ed4ef018c1016b49cd88410333383f60c103e9c6ab00410191d09938c102b09eaea84103dc06ad40c102da235260410289f00918c10071a47c884102d031f260c1012dd6000041014f7e6a38c102e791b5a84102dc7b3a40c102e95ed7604102e9525e18c1025b79738841036202a160c103220155004102d85c4f38c1018851aca84100d2cfcf40c1021d9814604100d9488f18c1001dd3d28841038bdd3c60c103597c8e00410260502438c101a2b7e7a841003cc95040c100c26991604103e0b1f818c103252cb58841004c786760c10067fc23004100cb948138c103b16cd6a84101ad7c6540c101bcc22a60410081959118c103109f348841033f332a60c1024f06b800410394377238c10109056da8410186c52240c1020024ff60410345dfd618c101caf0ab884103c6830960c10207d6ad00410270791738c1038fed24a8410160ebc740c103e3698c604100e4863718c101bd965a884101e1e8d460c1008aeda600410377c3dc38c101ce392fa841007474a840c102ac0ef96041021c1d1018c100415d6d884102985b5f60c1031eeb0b0041003f067938c10078028ea841038be14d40c10278813260410184a46918c100746e1c884103964b1260c102e06d2000410394d3ca38c100a9cc15a8410282f55a40c103bd34f76041039943fe18c101f45c5388410074e9c160c101ad1f75004101a1c72f38c1026f324ca84101de8c2f40c1038308b46041013900af18c101378e328841020a961c60c102f272ae004103c3474438c1022c2807a84100cd2e7040c1005037b160410269659818c1009014558841037ab90760c10365808300410368c1a138c101677976a841003bf7c540c103b9754a604102e4ab3118c100f82e94884103f5bf0a60c10036a2d800410359c05238c100c582cda84100d4d80240c1001f07df6041034ae47618c101f0090b8841025c9ca960c10136128d004103e377f738c10036a0c4a84101fe4fa740c1034aa86c604101c8ba5718c102f3223a8841031af87460c101eab346004103431f7c38c1001aa4cfa84102bfc50840c103118319604103265f7018c103cbd54d884101cd42bf60c10019d92b00410134e61938c100b12b2ea84102e5662d40c101d776d26041020a318918c100f47ffc88410093ac7260c100f1f38000410186d0ea38c10028dd35a8410394bbba40c1010e62576041029ab0de18c1025b49f388410189f92160c10396d8d5004100555ccf38c1006ce62ca84100a1bd4f40c100fe3194604100850d0f18c101013d52884100413abc60c103a69d0e004100c9b6a438c103087867a841025d24d040c101d5fd1160410168f07818c1021da5358841014c10e760c10372bba3004101293f0138c103c29556a84101b917e540c10305e5aa604101b8771118c1017588b4884103bfccaa60c1011608380041028d81f238c1017f18eda841010e79a240c100628c7f6041034f945618c1007b972b88410259bb8960c10090d82d00410235b29738c1024fb3a4a84103093f4740c100cf800c6041038141b718c10047b7da884102baa25460c100d5b726004102ad775c38c1025600afa841002d6a2840c101a18279604102be7c9018c100a81eed884101418bdf60c1026aa28b004101d217f938c102c37b0ea84102cc7ecd40c1025ad7b2604100cf31e918c1005fcf9c884101bb099260c100defda0004102cb224a38c1015e1c95a84100aa6dda40c100f47977604102debf7e18c1026114d3884100708d4160c101e2c1f5004101328aaf38c1008818cca84100ceafaf40c1026dd034604101599b2f18c101487fb2884102ac559c60c1001f9f2e0041029cc8c438c100f2e287a84101a9cbf040c101183e31604103316a1818c100d5f8d58841036d288760c100a4ff03004103c7cf2138c1000890f6a8410373cf4540c101623fca604102d508b118c10310611488410374ff8a60c1006961580041038d32d238c102a9624da84100907f8240c102759b5f6041005974f618c10292928b88410158862960c10114570d0041027a5a7738c10047ad44a84103f0c02740c102c6b3ec604100ed03d718c103cb92ba884102cd54f460c102426fc60041031c3cfc38c10312094fa8410091688840c103a3a8996041000a8cf018c101597fcd884102439a3f60c103a878ab004100b87a9938c100fa28aea84100fea0ad40c103ff295260410074460918c1014aba7c8841014fcbf260c10000000000410⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 28 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 28 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 28 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 28 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 28 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 28 12 32 5 (by decide) (by decide +kernel))
            (branch (a := 28) (p := 32)
              (branch (a := 28) (p := 64)
                (tape_leaf tape sound 28 28 128 9 (by decide) (by decide +kernel))
                (branch (a := 92) (p := 128)
                  (tape_leaf tape sound 28 92 256 13 (by decide) (by decide +kernel))
                  (branch (a := 220) (p := 256)
                    (branch (a := 220) (p := 512)
                      (branch (a := 220) (p := 1024)
                        (tape_leaf tape sound 28 220 2048 19 (by decide) (by decide +kernel))
                        (branch (a := 1244) (p := 2048)
                          (branch (a := 1244) (p := 4096)
                            (branch (a := 1244) (p := 8192)
                              (tape_leaf tape sound 28 1244 16384 25 (by decide) (by decide +kernel))
                              (branch (a := 9436) (p := 16384)
                                (tape_leaf tape sound 28 9436 32768 28 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 28 25820 32768 27 (by decide) (by decide +kernel))))
                            (tape_leaf tape sound 28 5340 8192 23 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 28 3292 4096 21 (by decide) (by decide +kernel))))
                      (branch (a := 732) (p := 1024)
                        (branch (a := 732) (p := 2048)
                          (tape_leaf tape sound 28 732 4096 21 (by decide) (by decide +kernel))
                          (branch (a := 2780) (p := 4096)
                            (tape_leaf tape sound 28 2780 8192 23 (by decide) (by decide +kernel))
                            (branch (a := 6876) (p := 8192)
                              (branch (a := 6876) (p := 16384)
                                (tape_leaf tape sound 28 6876 32768 28 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 28 23260 32768 27 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 28 15068 16384 25 (by decide) (by decide +kernel)))))
                        (tape_leaf tape sound 28 1756 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 28 476 512 15 (by decide) (by decide +kernel)))))
              (branch (a := 60) (p := 64)
                (tape_leaf tape sound 28 60 128 9 (by decide) (by decide +kernel))
                (branch (a := 124) (p := 128)
                  (branch (a := 124) (p := 256)
                    (tape_leaf tape sound 28 124 512 16 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 28 380 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 28 252 256 13 (by decide) (by decide +kernel))))))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (branch (a := 2) (p := 32)
              (branch (a := 2) (p := 64)
                (tape_leaf tape sound 28 2 128 9 (by decide) (by decide +kernel))
                (branch (a := 66) (p := 128)
                  (branch (a := 66) (p := 256)
                    (tape_leaf tape sound 28 66 512 15 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 28 322 512 17 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 28 194 256 13 (by decide) (by decide +kernel))))
              (branch (a := 34) (p := 64)
                (tape_leaf tape sound 28 34 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 28 98 128 10 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 28 18 32 7 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 28 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 28 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 28 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 28 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤28 ∧ gstep (tr (row n 260)) (cut n+d)=false :=
  finish (q := 260) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(28+1) = (260 : Nat) % 2^(28+1)) :
    ∃ d, d≤28 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x08
