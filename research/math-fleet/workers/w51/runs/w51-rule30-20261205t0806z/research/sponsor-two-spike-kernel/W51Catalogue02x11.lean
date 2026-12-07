module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2052, 1792, 512, 0x25f0000020101870af56a0102db364ac20102e233baaa010190bf43020101f887806a0102831d97c201031908c1aa0101f765760201038719736a010384ae74c201005e264caa0102baf1d1020103b904ea6a0101aa346dc20100d2fd23aa0102cd02a0020100cd1c156a01005ced6ac2010183f51aaa01005d91e3020101976a206a0101d055b7c201018aa521aa01016e4a560201038e95d36a0100c5a414c20100a7a2ecaa0103c4da710201014e480a6a010031bccdc20100e43b43aa01008fae800201038737756a010043d0cac20101e81c3aaa010037c2c3020100406e006a01025f2117c20103941f41aa0101d4cff6020103dbb5f36a0101796af4c2010053a1ccaa01012a5651020102d87a6a6a0100b6a7edc201033043a3aa0103f40a20020102f8f1956a01017b71eac20100d1b19aaa01017aa7630201018a02a06a0101655b37c2010209eda1aa01026790d6020103166a536a0101aa1c94c201008d516caa0102fb19f1020101d3e78a6a0101713b4dc20102c6c8c3aa01026fb30002010146f7f56a010156c34ac20100f6d4baaa0100eae643020100b0bc806a0100af4c97c2010353ddc1aa010369547602010110ee736a0101c2db74c2010162274caa010317ccd102010151e3ea6a0100d7f36dc2010341f223aa01006965a00201035aa3156a0100cdac6ac20101efca1aaa0102f78ce30201039c67206a0103a19eb7c201021ed621aa01006d4b560201034ad2d36a0100c96f14c20102ef69ecaa0101033171020103727d0a6a0101cd15cdc20102625a43aa010204f38002010135b4756a0102f26bcac20100a49d3aaa0102c1c1c3020103bde3006a010255ae17c20101aad841aa0102d4b4f60201013984f36a0103d665f4c201024ed6ccaa010281ed51020103e4476a6a0103dcfeedc2010002f6a3aa01028193200201038d7c956a010312f2eac201018a1c9aaa0101e71c63020100aae9a06a010389a237c201003ad0a1aa010145ffd602010393af536a01037c2d94c20103f0446caa01026f9cf102010302808a6a010242d04dc2010197fbc3aa01039d0400020103db76f56a010215324ac20101567fbaaa0103309343020102ba1b806a01006d1197c20103b90cc1aa0103a3c97602010357ad736a0100223a74c201021f8a4caa0103fb85d10201017e50ea6a0101ef506dc20102b7d123aa0103ca3ea0020103b258156a01011ef16ac2010284d11aaa0103a14de30201018956206a0102b201b7c20102c53921aa01015c1656020102fdc9d36a0100247014c201032b76ecaa0100bbae71020102ad540a6a01006ee0cdc20101611743aa010368b280020100205b756a0100558ccac20103fc283aaa0102655ec3020100a2ea006a01011ce517c201015ca341aa01025c23f60201008571f36a0103bcc6f4c201032055ccaa010004ea51020101936e6a6a01033b03edc2010049afa3aa0101f21620020102db4d956a0100206deac20102ca7d9aaa0101920b63020102214ea06a0103cb3737c20101d729a1aa0100503cd6020102c21e536a010245e894c20103e3156caa010268cdf102010312c38a6a0103038f4dc20103442cc3aa0100c67f00020100d533f56a010142ff4ac20100d460baaa0101da3a43020101fd58806a0101aa9897c201032709c1aa0103d0f076020101d5b2736a0100fae774c201036d634caa0100d228d1020102ba1fea6a010138076dc20102a78e23aa01006fc1a002010067bf156a0100e0906ac20100f4e61aaa01015d10e302010340eb206a010207c2b7c20103a55a21aa010068ef56020100ad16d36a0101a61b14c201025ab5ecaa0101b33d7102010277490a6a0102fc09cdc201038f1e43aa0100cebf800201028b38756a01039027cac2010016793aaa01008025c302010063a7006a0103c82a17c20100cc9c41aa01018118f60201014600f36a0102e969f4c2010005c2ccaa010349c951020102e3336a6a01035d52edc201033ae2a3aa0103bb3f20020100fe20956a0102d1b6eac20102c0909aaa0102da4863020101068da06a01008ade37c201033f6ca1aa0103f5c3d6020100712b536a010185b194c2010195906caa010096b8f1020101f7348a6a010373fc4dc20100bb0fc3aa010251a000020102d32af56a010050564ac2010199d3baaa0100611f430201003927806a0102483d97c2010359e8c1aa01008345760201005479736a0102e14e74c2010297c64caa01014611d10201012a64ea6a0103a4146dc20100039d23aa0102f9e2a002010276bc156a0103e30d6ac20102c5551aaa01039d71e3020103348a206a01019cf5b7c2010361c521aa01017faa560201029d35d36a01027d4414c20101f682ecaa010130fa710201008a280a6a010352dccdc201006d5b43aa0102e24e80020102bb97756a010110b0cac2010345fc3aaa010268e2c3020101154e006a0102894117c201009dff41aa0100462ff602010216d5f36a0101ee0af4c201006b01ccaa01010d7651020103ed5a6a6a0101a287edc201019923a3aa0102d2ea20020103c991956a01036cd1eac2010178919aaa010307876302010360a2a06a0101b63b37c20103820da1aa010229b0d60201029e0a536a0101efbc94c2010375b16caa0102cb39f10201025ec78a6a0103b39b4dc201004c68c3aa0101fc13000201037397f56a0101f4e34ac201002274baaa0101f98643020100b41c806a010319ac97c2010287bdc1aa0101e8b476020102e50e736a0102fbfb74c201039e474caa010055acd10201004803ea6a0101d5536dc20103561223aa01020485a0020103a303156a01024b8c6ac201023cea1aaa01008c6ce3020102a047206a0102737eb7c201037e3621aa010135ab560201038072d36a01007d4f14c201017b09ecaa0102d55171020101759d0a6a01018075cdc20100c2fa43aa01037453800201009954756a0101f00bcac20103c57d3aaa010245e1c30201039a43006a010369ce17c20101a23841aa0102b814f602010163e4f36a0100d3c5f4c2010285b6ccaa01006d4d51020101c7276a6a0100951eedc20103ef56a3aa0101f5f32002010030dc956a0100a192eac20102347c9aaa01012bfc630201010809a06a0103e2c237c201009f30a1aa0102709fd6020102ab0f536a0100b34d94c2010278246caa0102d2bcf1020103ec608a6a010193b04dc2010379dbc3aa01039564000201000e56f56a010315524ac20103739fbaaa01018ab343020100bcbb806a0100ca3197c20100acecc1aa010214a976020103fa8d736a0102639a74c201019daa4caa01034e25d1020100c7b0ea6a01010e706dc2010197b123aa01009fdea00201025638156a01015fd16ac20100a9b11aaa010369ede302010148b6206a0100d061b7c2010168d921aa0102857656020103c5a9d36a0101315014c20101fd16ecaa0101558e710201029a740a6a01036f80cdc20101733743aa0102755280020103107b756a01007daccac20103e7083aaa0100a3fec30201020f8a006a0102e50517c20102264341aa0100d0c3f6020102e291f36a0100b026f4c20102d8b5ccaa01016b4a5102010286ce6a6a0102c663edc201035ecfa3aa010372f620020101e12d956a0101b90deac20100585d9aaa0100a9eb63020100856ea06a01008a5737c20101df09a1aa0100e6dcd6020103c5fe536a01002ac894c2010045b56caa01031f6df1020103fd238a6a010276ef4dc201030a0cc3aa0101be9f00020100a413f56a0103755f4ac201037e80baaa01021a5a4302010078f8806a010365f897c2010258a9c1aa01008e5076020101a2d2736a0101b18774c20102f6834caa0100f1c8d102010167bfea6a010189a76dc20102e42e23aa0103fce1a0020102e41f156a01023c306ac201000a061aaa0103f2b0e3020102b5cb206a01017ca2b7c20100537a21aa0100af8f56020103fdf6d36a010293fb14c201029cd5ecaa0102749d71020101cc290a6a0101a4e9cdc2010084be43aa0101401f8002010279d8756a0102bc47cac20102be993aaa0102b885c3020101d6c7006a0102c24a17c20102517c41aa010016f8f6020100ed20f36a01037b09f4c2010132a2ccaa010216a9510201024c536a6a01016a32edc201020742a3aa0100aa9f200201002980956a01022a96eac20101efb09aaa0100dca86302010333eda06a01003afe37c20102d9cca1aa01037523d6020102bf8b536a0100a05194c2010315f06caa01027398f1020102e5d48a6a01036adc4dc20100b6efc3aa010000000002010⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 32 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 32 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 32 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 32 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 32 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 32 12 32 5 (by decide) (by decide +kernel))
            (branch (a := 28) (p := 32)
              (branch (a := 28) (p := 64)
                (tape_leaf tape sound 32 28 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 32 92 128 9 (by decide) (by decide +kernel)))
              (branch (a := 60) (p := 64)
                (tape_leaf tape sound 32 60 128 9 (by decide) (by decide +kernel))
                (branch (a := 124) (p := 128)
                  (branch (a := 124) (p := 256)
                    (tape_leaf tape sound 32 124 512 13 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 32 380 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 32 252 256 12 (by decide) (by decide +kernel))))))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (branch (a := 2) (p := 32)
              (branch (a := 2) (p := 64)
                (branch (a := 2) (p := 128)
                  (branch (a := 2) (p := 256)
                    (branch (a := 2) (p := 512)
                      (branch (a := 2) (p := 1024)
                        (tape_leaf tape sound 32 2 2048 18 (by decide) (by decide +kernel))
                        (branch (a := 1026) (p := 2048)
                          (tape_leaf tape sound 32 1026 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 3074) (p := 4096)
                            (tape_leaf tape sound 32 3074 8192 23 (by decide) (by decide +kernel))
                            (branch (a := 7170) (p := 8192)
                              (branch (a := 7170) (p := 16384)
                                (tape_leaf tape sound 32 7170 32768 26 (by decide) (by decide +kernel))
                                (branch (a := 23554) (p := 32768)
                                  (tape_leaf tape sound 32 23554 65536 30 (by decide) (by decide +kernel))
                                  (branch (a := 56322) (p := 65536)
                                    (tape_leaf tape sound 32 56322 131072 32 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 32 121858 131072 31 (by decide) (by decide +kernel)))))
                              (tape_leaf tape sound 32 15362 16384 25 (by decide) (by decide +kernel))))))
                      (tape_leaf tape sound 32 514 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 32 258 512 13 (by decide) (by decide +kernel)))
                  (branch (a := 130) (p := 256)
                    (tape_leaf tape sound 32 130 512 13 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 32 386 512 14 (by decide) (by decide +kernel))))
                (tape_leaf tape sound 32 66 128 9 (by decide) (by decide +kernel)))
              (branch (a := 34) (p := 64)
                (tape_leaf tape sound 32 34 128 9 (by decide) (by decide +kernel))
                (branch (a := 98) (p := 128)
                  (branch (a := 98) (p := 256)
                    (branch (a := 98) (p := 512)
                      (branch (a := 98) (p := 1024)
                        (branch (a := 98) (p := 2048)
                          (tape_leaf tape sound 32 98 4096 21 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 32 2146 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 1122) (p := 2048)
                          (tape_leaf tape sound 32 1122 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 32 3170 4096 19 (by decide) (by decide +kernel))))
                      (branch (a := 610) (p := 1024)
                        (branch (a := 610) (p := 2048)
                          (tape_leaf tape sound 32 610 4096 19 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 32 2658 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 32 1634 2048 18 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 32 354 512 13 (by decide) (by decide +kernel)))
                  (branch (a := 226) (p := 256)
                    (tape_leaf tape sound 32 226 512 13 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 32 482 512 15 (by decide) (by decide +kernel))))))
            (tape_leaf tape sound 32 18 32 7 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 32 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 32 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 32 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 32 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 32 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 32 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤32 ∧ gstep (tr (row n 2052)) (cut n+d)=false :=
  finish (q := 2052) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(32+1) = (2052 : Nat) % 2^(32+1)) :
    ∃ d, d≤32 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x11
