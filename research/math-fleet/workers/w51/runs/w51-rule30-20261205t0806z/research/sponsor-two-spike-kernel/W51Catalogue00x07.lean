module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x07
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨129, 28, 256, 0x2640000002042dd3793e020404c2971c0204062f121a020422fa371002043e8654ae020434dab3cc0204018e04ca0204204506c0020422aa7b7e02040421845c02043d6f30da02042942d05002041865d9ee020421bc4f0c02042dae6a0a02041b48e600020422a7833e02040af9011c02041db1041a020424e229100204131b3eae0204212d55cc020428ea46ca0204110db8c00204252a257e02042b863e5c02043c9d76da0204164c8a5002043f0473ee02041d89410c02040075fc0a02042fa4700002042d58493e02043956071c02043eae621a020437a8c71002042c4ce4ae02041d8ba3cc02042ca614ca0204321916c002041caccb7e0204367dd45c0204275960da02042c36205002041b80a9ee020436ecff0c020406dc5a0a02041421d60002042227333e02040dd7511c02043ac0d41a0204244df910020420a06eae02043230c5cc0204352ad6ca0204303fc8c002040a68557e02043cbf4e5c0204088566da020427753a5002043a9f03ee02042a05310c020433fd0c0a020420f8e000020426cd993e020412ccf71c02043858321a0204154cd7100204120034ae02043a84d3cc02041f2ae4ca02040feae6c002041ed21b7e0204084de45c0204385dd0da020434f17050020422d1f9ee020414ec6f0c02042dcc4a0a020416b2860002042c3ee33e0204132ce11c02041edf641a0204127b49100204284adeae02042a72b5cc020429d1a6ca0204120b98c002042f2e057e020430d19e5c0204023856da02041095ea500204205293ee02042b77210c020428995c0a0204219a900002043f36a93e020419bee71c02043a7ec21a02042da0a710020439ad04ae02041ac8c3cc02041348f4ca020438ddf6c0020432832b7e02041963345c020418bf00da020412e500500204177f89ee020415f95f0c020401b6fa0a0204377b3600020423bc533e02040359311c020428e2b41a020411629910020439c58eae020436aea5cc02042a3e36ca02041c1ce8c002040b37757e02042b576e5c0204028ec6da020421a6da5002041576e3ee020414d1510c02041b282c0a02040560800002041e9df93e02042b5a171c02043970921a0204313cb71002042851d4ae0204306333cc02042d8c84ca02042db986c0020437dbfb7e02041274045c020431f1b0da0204139250500204106359ee020403ebcf0c02040130ea0a020402a8660002042542033e02040b33811c02040cfb841a02040f2fa91002041198beae020438d1d5cc02040120c6ca0204266138c00204186da57e02043f62be5c02042369f6da020430e40a5002043d51f3ee02041efbc10c020421657c0a020431b5f000020414bcc93e0204250e871c02040be0e21a0204327b471002042c3664ae02042ded23cc0204085294ca0204240696c002043dc64b7e02040445545c02043250e0da02042d08a05002043f4629ee020438437f0c0204332eda0a02041471560002042031b33e020403f8d11c02040d5c541a02042e9779100204038ceeae0204089945cc02041f2356ca020410c948c002043234d57e02043a48ce5c02041834e6da020420deba50020431d883ee02041759b10c020425058c0a020432e3600002042e36193e020417e2771c02040194b21a02041d48571002040477b4ae0204273053cc020413bc64ca02040c9666c002043a489b7e02042021645c02040c3550da02040b55f0500204318b79ee020408a0ef0c0204093dca0a020405eb060002040166633e02041ed5611c0204340ee41a02040b1dc9100204018d5eae0204342435cc0204302026ca02041cb218c002040da4857e020424f91e5c02042c2ad6da020419f66a500204033013ee0204390ca10c02041898dc0a0204248910000204399c293e02042a9d671c0204137e421a020413d427100204313484ae02043baa43cc0204309774ca020408c376c002042993ab7e02041b3fb45c0204280380da02043d8a80500204147009ee02041b26df0c0204066c7a0a02043cd9b60002040e3cd33e020403f2b11c02041d7e341a0204043c19100204191a0eae0204209225cc0204328db6ca02040e3e68c002042be3f57e02040003ee5c0204162446da020433a15a500204182f63ee020410b9d10c020414d4ac0a0204000000000204⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 31 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 31 0 16 16 (by decide) (by decide +kernel))
          (tape_leaf tape sound 31 8 16 17 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 31 4 8 14 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 31 2 16 17 (by decide) (by decide +kernel))
          (tape_leaf tape sound 31 10 16 16 (by decide) (by decide +kernel)))
        (branch (a := 6) (p := 8)
          (branch (a := 6) (p := 16)
            (branch (a := 6) (p := 32)
              (branch (a := 6) (p := 64)
                (tape_leaf tape sound 31 6 128 23 (by decide) (by decide +kernel))
                (branch (a := 70) (p := 128)
                  (branch (a := 70) (p := 256)
                    (branch (a := 70) (p := 512)
                      (tape_leaf tape sound 31 70 1024 29 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 31 582 1024 31 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 31 326 512 27 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 31 198 256 26 (by decide) (by decide +kernel))))
              (branch (a := 38) (p := 64)
                (tape_leaf tape sound 31 38 128 23 (by decide) (by decide +kernel))
                (branch (a := 102) (p := 128)
                  (branch (a := 102) (p := 256)
                    (branch (a := 102) (p := 512)
                      (tape_leaf tape sound 31 102 1024 31 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 31 614 1024 29 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 31 358 512 27 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 31 230 256 26 (by decide) (by decide +kernel)))))
            (branch (a := 22) (p := 32)
              (branch (a := 22) (p := 64)
                (tape_leaf tape sound 31 22 128 23 (by decide) (by decide +kernel))
                (tape_leaf tape sound 31 86 128 25 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 31 54 64 20 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 31 14 16 17 (by decide) (by decide +kernel)))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 31 1 8 14 (by decide) (by decide +kernel))
        (tape_leaf tape sound 31 5 8 14 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 31 3 8 14 (by decide) (by decide +kernel))
        (tape_leaf tape sound 31 7 8 14 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤31 ∧ gstep (tr (row n 129)) (cut n+d)=false :=
  finish (q := 129) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(31+1) = (129 : Nat) % 2^(31+1)) :
    ∃ d, d≤31 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x07
