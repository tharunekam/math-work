section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace W844MiddleBenchmark
theorem PLy : PrimeList 3036 (primes 3036) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 3036) 0 = true := by decide +kernel
theorem sorted : (primes 3036).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
def PLm : ℕ := 0x8e84224a84acce66064c0a860aa4a42c4686062406c8cc062c08884e8a0400a082806a00c80e00e00062000020060206a0e40a8c4c86c8468662acec402022400ea28268e8ac4e0e4a24c0e2c0ca084088400460e82044082caa80e4008288080c6226004ac0e84428ce4e26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x404ac4a068402000a882e060e0484ac22828084a402220a88266068044e2ca44646e04aa06a0e40aec8ce66e8e48e8e00808e442222804a860804002aa4c848460446804064220a0848a26080c24e60e268ee28202c8aae640044e0266686466e20888cea4060288c420208000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 3036 3 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 3036) 410 := by decide +kernel
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact 28006150079 3036 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm

noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A

theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 28006150079 3036 410 54 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 28006150079 3036 410 54 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 28006150079 3036 410 54 A S)
        (W844MiddleExact.runExact 28006150079 3036 410 54 S n (Nat.add A S))
    rw [hb, ih]

abbrev At (A : ℕ) (v : ℤ) := state 28006150079 3036 410 54 A = v

theorem beginState : At 0 0 := start _ _ _ _

theorem advance (A S n : ℕ) (before delta after : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 28006150079) (y := 3036) (Re := 410) (s := 54)
    (by decide) (by decide) sorted (by decide) hS n A
  have eqStep : state 28006150079 3036 410 54 (A+n*S) =
      state 28006150079 3036 410 54 A + W844MiddleExact.runExact 28006150079 3036 410 54 S n A := by
    simpa only [Int.ModEq, Int.emod_zero] using hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
theorem at20480 : At 20480 (-131151913) := advance 0 4096 5 0 (-131151913) (-131151913) beginState
theorem at28672 : At 28672 (-175119363) := advance 20480 4096 2 (-131151913) (-43967450) (-175119363) at20480
theorem at40960 : At 40960 (-232429917) := advance 28672 4096 3 (-175119363) (-57310554) (-232429917) at28672
theorem at57344 : At 57344 (-297649198) := advance 40960 4096 4 (-232429917) (-65219281) (-297649198) at40960
theorem at86016 : At 86016 (-390346916) := advance 57344 4096 7 (-297649198) (-92697718) (-390346916) at57344
theorem at143360 : At 143360 (-525573275) := advance 86016 4096 14 (-390346916) (-135226359) (-525573275) at86016
theorem at274432 : At 274432 (-718120970) := advance 143360 4096 32 (-525573275) (-192547695) (-718120970) at143360
theorem at405504 : At 405504 (-836900174) := advance 274432 4096 32 (-718120970) (-118779204) (-836900174) at274432
theorem at536576 : At 536576 (-920286799) := advance 405504 4096 32 (-836900174) (-83386625) (-920286799) at405504
theorem at667648 : At 667648 (-983481309) := advance 536576 4096 32 (-920286799) (-63194510) (-983481309) at536576
theorem at798720 : At 798720 (-1033765354) := advance 667648 4096 32 (-983481309) (-50284045) (-1033765354) at667648
theorem at929792 : At 929792 (-1074797609) := advance 798720 4096 32 (-1033765354) (-41032255) (-1074797609) at798720
theorem at1048576 : At 1048576 (-1106164737) := advance 929792 4096 29 (-1074797609) (-31367128) (-1106164737) at929792
theorem at1572864 : At 1572864 (-1202536778) := advance 1048576 16384 32 (-1106164737) (-96372041) (-1202536778) at1048576
theorem at2097152 : At 2097152 (-1259463514) := advance 1572864 16384 32 (-1202536778) (-56926736) (-1259463514) at1572864
theorem at2621440 : At 2621440 (-1294819464) := advance 2097152 16384 32 (-1259463514) (-35355950) (-1294819464) at2097152
theorem at3145728 : At 3145728 (-1317004523) := advance 2621440 16384 32 (-1294819464) (-22185059) (-1317004523) at2621440
theorem at3670016 : At 3670016 (-1329827968) := advance 3145728 16384 32 (-1317004523) (-12823445) (-1329827968) at3145728
theorem at4194304 : At 4194304 (-1336319407) := advance 3670016 16384 32 (-1329827968) (-6491439) (-1336319407) at3670016
theorem at4620288 : At 4620288 (-1337967998) := advance 4194304 16384 26 (-1336319407) (-1648591) (-1337967998) at4194304
theorem exactMiddle : mid 28006150079 3036 410 = (-1337967998 : ℤ) := by
  have h := finish (x := 28006150079) (y := 3036) (Re := 410) (s := 54) (d := 15) (A := 4620288) (M := 0)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  have h' : mid 28006150079 3036 410 = state 28006150079 3036 410 54 4620288 := by
    simpa only [Int.ModEq, Int.emod_zero] using h
  exact h'.trans at4620288
end W844MiddleBenchmark
end

#print axioms W844MiddleBenchmark.exactMiddle
