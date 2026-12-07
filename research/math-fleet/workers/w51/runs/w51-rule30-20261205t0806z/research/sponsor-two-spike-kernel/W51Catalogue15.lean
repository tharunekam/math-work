module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue15
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨32768, 28, 256, 0x2a0d4d02000005bd1ff7e4f817c6f1e85c701f7d8b42486813146a72dc40169fd6c752b823ac6a0ccf301d50a2b213282fd6e2661b002ceb8defedf83e83f150117017c4ac46c36833fea8c941403ee19e0d67b8397c852f3c3031efee43a82833018f2198003bf07b880cf82d5ffa4e04701449a76e10683d4e093ea440397a63e2fab8281b52c75730145347031b28314a8d04e30034b2e03695f8343bb30af9702ab15027db6813511e102940151167c7cfb80852ac6f043035153615f0280e617257c0000e59837324f81ef4d3ba1c700c01ed0388681f78e56d1c4016bb0e5992b805831d348f30172d96ca532804e67e9a5b001f77a0992df829193c9551701d2a0dc38368130446a281402191e398a7b82451218dfc300536323b68281b71094558000a6c4246ccf81401da63447025c71ef15068095124dde440175aa1b3bab8224134e5173021238d0d5b280a25c4a52300384c7c5355f816ab8ca339700a9af6539b68002791fae94008c68fe20fb8260048e6c430230709963028335b750d80002d9a5b5864f80c170509dc7022f6a6d2c8683586b6a15c4006ae395ed2b823eee0414f30088b3b71932827bdcfd99b002ef1d1a26df807224305917012fc825543682859c0d7c140113b50ade7b819cd5c03bc303dba987728281b2efd2c18001facbf198cf835f538d58470231a4bbb9068343324f724400c254fb57ab83bb30710d7301ab23b009b2812dc7e48630028c5801215f81d8594647970094f202b5b68007b0059a9403b887a404fb81edb49b28430205a35e370282fb90ea4400033b270f0a4f80a6b0bf59c702f0dcc7908683679f2d09c4035d4925212b82b304d290f30165498ddd328248ee38ddb0005ce43ceadf80e1c917ed1703081fa8e03682baf77aa01402a84e24027b83546781b7c3009090d31e82830d38ee6d8003e0423734cf817643d4ac4702ea1f078d0683101637064402a37a0e83ab83bb8c6c897300f1064b6db281e157e79a3002dde830fd5f82c60508fb9703922dd111b682aa80f056940155a963d8fb81518e5674430063508d2b028171bc880000033c764cde4f809821d8a5c700306973c48683fd6cf68dc402055b09952b81ba595eacf302ccf4ab81328032e14941b0032442529edf80ffbe90611702ead4d3cc3682812ae8b414012e40c1767b80d86ab713c303fa6d539a8281cbefaa3980037c6931e0cf80075b1640470352b4c44106815750c08a4403e6d7fecfab83c43063557302c00ae291b2823b537b6e300185cf52895f808d57e98f970307037f5db68367a4cb22940200d7691cfb8276cfea504303f9b2957f0283f3dc311c000367395e124f825de75d81c700fd8a2398868367485231c400254d6b392b8173e53ae8f301d6b961853280ef3a0e45b00367a97332df8113829775170322e3ee583681f37d15881402676e682a7b807d7f533fc303e4407f1682836af9c07580037880f1cccf83ac161dd44703cd3528350682f2a13b7e4400e018f01bab82bff4143173017cc0e2b5b282de48d7f230005481d2155f819f7da7d39702f2dad959b6829325054e940343ec4fc0fb823afc794c4303f80dc7430283d3e2963800035d0b4b664f8071377b3dc700bd348e0c8680c34ffb35c4005864280d2b83230b3934f303e764a2b932808391f2b9b0025e2f8c86df80cedceb791702bd8a6f7436833fade45c1402a142bc7e7b821cb0a31bc3021d1d5b128283d97814a180017a26b7b8cf81bac0e33847012f824fd906823c4116d24403a98ddab7ab82022cd4ad730106838c69b2835b0a3ae630023e69b3815f8373d15c67970211c03615b682f39ccd7a940011bc3ca4fb80eb0a75c8430292728e570280fa1e5ea4000174c135aa4f82d47737b9c70052b577b086816c05e029c4008238a3412b83bb473a30f30202572a3d328347323f7db002a073e8cadf825b23c0cd1703a33117c0368337be41401401236c57e27b83d64aa657c302712c85be8281a21ae6cd8001f08d0714cf81e910ce4c4700ba8800ad0682dbf0a0a64401cfe0f963ab830dffb3a973024cb7478db28049e14f3a300266be25dd5f8350cbfddb97001d6a6bb1b681f63521b694023c29d5b8fb83a71d9c5443033848c20b028000000020000⟩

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
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 17 72 1024 17 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 584 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 17 104 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 616 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 232 256 12 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 32768)) (cut n+d)=false :=
  finish (q := 32768) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (32768 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue15
