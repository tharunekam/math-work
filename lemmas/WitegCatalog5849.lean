module
prelude
public import Init.ByCases
public import WitegTerminalWitness
public import WitegPruneRow5849
@[expose] public section
namespace WitegCatalog5849
noncomputable section
open WitegTerminalWitness
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private abbrev terms := WitegPruneRow5849.cfg.terminals
private def cells0 : List Witness := [.outside,.divisor 3,.divisor 2239,.divisor 3,.divisor 7,.divisor 3,.outside,.divisor 5,.divisor 11697,.divisor 5,.divisor 68421601,.divisor 5,.outside,.divisor 3,.divisor 23,.divisor 11697,.divisor 73,.divisor 3,.outside,.divisor 7,.divisor 23395,.divisor 89,.divisor 11697,.divisor 30091,.outside,.divisor 3,.divisor 7,.divisor 3,.divisor 239,.divisor 11697,.outside,.divisor 5,.divisor 46791,.divisor 23395,.divisor 273686407,.divisor 5,.outside,.divisor 3,.divisor 47,.divisor 3,.divisor 7,.divisor 3,.outside,.divisor 17,.divisor 93583,.divisor 17,.divisor 23395,.divisor 7,.outside,.divisor 3,.divisor 71,.divisor 46791,.divisor 89,.divisor 3,.outside,.divisor 5,.divisor 187167,.divisor 5,.divisor 1094745631,.divisor 23395]
private theorem audit0 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 0 10 5) cells0 = true := by decide +kernel
private def cells10 : List Witness := [.outside,.divisor 3,.divisor 7,.divisor 3,.listed,.divisor 3,.divisor 3,.divisor 101,.divisor 374335,.divisor 93583,.divisor 46791,.divisor 7079,.listed,.divisor 3,.divisor 193847,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 748671,.divisor 5,.divisor 4378982527,.divisor 5,.divisor 7,.divisor 3,.divisor 41,.divisor 187167,.listed,.divisor 46791,.divisor 3,.divisor 7,.divisor 1497343,.divisor 17,.divisor 93583,.divisor 17,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 23,.divisor 3,.divisor 3,.divisor 5,.divisor 2994687,.divisor 374335,.divisor 17515930111,.divisor 5,.listed,.divisor 3,.divisor 79,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 112901,.divisor 5989375,.divisor 4151639,.divisor 187167,.divisor 93583]
private theorem audit10 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 10 10 5) cells10 = true := by decide +kernel
private def cells20 : List Witness := [.divisor 7,.divisor 3,.divisor 89,.divisor 748671,.divisor 73,.divisor 3,.divisor 3,.divisor 5,.divisor 11978751,.divisor 5,.divisor 70063720447,.divisor 5,.divisor 47,.divisor 3,.divisor 7,.divisor 3,.divisor 33373724759,.divisor 3,.divisor 3,.divisor 17,.divisor 23957503,.divisor 1497343,.divisor 374335,.divisor 17,.divisor 31,.divisor 3,.divisor 23,.divisor 3,.divisor 7,.divisor 187167,.divisor 3,.divisor 5,.divisor 47915007,.divisor 5,.divisor 280254881791,.divisor 5,.divisor 7,.divisor 3,.divisor 2255023,.divisor 2994687,.divisor 113,.divisor 3,.divisor 3,.divisor 7,.divisor 95830015,.divisor 43,.divisor 748671,.divisor 43,.divisor 233,.divisor 3,.divisor 7,.divisor 3,.divisor 6761,.divisor 3,.divisor 3,.divisor 5,.divisor 191660031,.divisor 5989375,.divisor 1121019527167,.divisor 374335]
private theorem audit20 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 20 10 5) cells20 = true := by decide +kernel
private def cells30 : List Witness := [.listed,.divisor 3,.divisor 9679,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 17,.divisor 383320063,.divisor 17,.divisor 1497343,.divisor 7,.divisor 7,.divisor 3,.divisor 73,.divisor 11978751,.divisor 281,.divisor 3,.divisor 3,.divisor 5,.divisor 766640127,.divisor 5,.divisor 4484078108671,.divisor 5,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 276151,.divisor 748671,.divisor 3,.divisor 173,.divisor 1533280255,.divisor 23957503,.divisor 2994687,.divisor 89,.divisor 223,.divisor 3,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 3066560511,.divisor 5,.divisor 17936312434687,.divisor 5,.divisor 7,.divisor 3,.listed,.divisor 47915007,.divisor 23,.divisor 3,.divisor 3,.divisor 7,.divisor 6133121023,.divisor 17,.divisor 5989375,.divisor 1497343]
private theorem audit30 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 30 10 5) cells30 = true := by decide +kernel
private def cells40 : List Witness := [.divisor 13367,.divisor 3,.divisor 7,.divisor 3,.divisor 2671,.divisor 3,.divisor 3,.divisor 5,.divisor 12266242047,.divisor 95830015,.divisor 71745249738751,.divisor 5,.divisor 431,.divisor 3,.divisor 89,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 61837,.divisor 24532484095,.divisor 31333,.divisor 11978751,.divisor 7,.divisor 7,.divisor 3,.divisor 263,.divisor 191660031,.divisor 12154057,.divisor 2994687,.divisor 3,.divisor 5,.divisor 49064968191,.divisor 5,.divisor 286980998955007,.divisor 5,.divisor 2351,.divisor 3,.divisor 7,.divisor 3,.divisor 2383,.divisor 3,.divisor 3,.divisor 17,.divisor 98129936383,.divisor 383320063,.divisor 23957503,.divisor 17,.divisor 127,.divisor 3,.divisor 192833685599,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 196259872767,.divisor 5,.divisor 1147923995820031,.divisor 5989375]
private theorem audit40 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 40 10 5) cells40 = true := by decide +kernel
private def cells50 : List Witness := [.divisor 7,.divisor 3,.divisor 73,.divisor 766640127,.divisor 93097,.divisor 3,.divisor 3,.divisor 7,.divisor 392519745535,.divisor 5399,.divisor 47915007,.divisor 19,.divisor 6361,.divisor 3,.divisor 7,.divisor 3,.divisor 71,.divisor 3,.divisor 3,.divisor 5,.divisor 785039491071,.divisor 1533280255,.divisor 4591695983280127,.divisor 5,.divisor 31,.divisor 3,.divisor 41,.divisor 3,.divisor 7,.divisor 11978751,.divisor 3,.divisor 17,.divisor 1570078982143,.divisor 17,.divisor 95830015,.divisor 7,.divisor 7,.divisor 3,.divisor 197273,.divisor 3066560511,.divisor 73,.divisor 3,.divisor 3,.divisor 5,.divisor 3140157964287,.divisor 5,.divisor 18366783933120511,.divisor 5,.divisor 179951,.divisor 3,.divisor 7,.divisor 3,.divisor 85112431,.divisor 3,.divisor 3,.divisor 29,.divisor 6280315928575,.divisor 6133121023,.divisor 191660031,.divisor 23957503]
private theorem audit50 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 50 10 5) cells50 = true := by decide +kernel
private def cells60 : List Witness := [.listed,.divisor 3,.divisor 119104640116127,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 12560631857151,.divisor 5,.divisor 73467135732482047,.divisor 5,.divisor 7,.divisor 3,.listed,.divisor 12266242047,.divisor 2924231,.divisor 3,.divisor 3,.divisor 7,.divisor 25121263714303,.divisor 17,.divisor 383320063,.divisor 17,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 1001308169,.divisor 47915007,.divisor 3,.divisor 5,.divisor 50242527428607,.divisor 24532484095,.divisor 293868542929928191,.divisor 5,.divisor 193707721,.divisor 3,.divisor 97,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 19,.divisor 100485054857215,.divisor 29,.divisor 766640127,.divisor 7,.divisor 7,.divisor 3,.divisor 23,.divisor 49064968191,.divisor 438698128127377,.divisor 3,.divisor 3,.divisor 5,.divisor 200970109714431,.divisor 5,.divisor 1175474171719712767,.divisor 95830015]
private theorem audit60 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 60 10 5) cells60 = true := by decide +kernel
private def cells70 : List Witness := [.divisor 228479,.divisor 3,.divisor 7,.divisor 3,.divisor 30535616641,.divisor 3,.divisor 3,.divisor 17,.divisor 401940219428863,.divisor 98129936383,.divisor 1533280255,.divisor 17,.divisor 439,.divisor 3,.divisor 1511,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 803880438857727,.divisor 5,.divisor 4701896686878851071,.divisor 5,.divisor 7,.divisor 3,.divisor 41,.divisor 196259872767,.divisor 73,.divisor 191660031,.divisor 3,.divisor 7,.divisor 1607760877715455,.divisor 38921,.divisor 3066560511,.divisor 29,.divisor 127,.divisor 3,.divisor 7,.divisor 3,.divisor 79,.divisor 3,.divisor 3,.divisor 5,.divisor 3215521755430911,.divisor 392519745535,.divisor 18807586747515404287,.divisor 5,.divisor 2687,.divisor 3,.divisor 71,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 17,.divisor 6431043510861823,.divisor 17,.divisor 6133121023,.divisor 383320063]
private theorem audit70 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 70 10 5) cells70 = true := by decide +kernel
private def cells80 : List Witness := [.divisor 7,.divisor 3,.divisor 103,.divisor 785039491071,.divisor 199,.divisor 3,.divisor 3,.divisor 5,.divisor 12862087021723647,.divisor 5,.divisor 75230346990061617151,.divisor 5,.divisor 167,.divisor 3,.divisor 7,.divisor 3,.divisor 23,.divisor 3,.divisor 3,.divisor 43,.divisor 25724174043447295,.divisor 1570078982143,.divisor 12266242047,.divisor 43,.divisor 31,.divisor 3,.divisor 22060393,.divisor 3,.divisor 7,.divisor 766640127,.divisor 3,.divisor 5,.divisor 51448348086894591,.divisor 5,.divisor 300921387960246468607,.divisor 5,.divisor 7,.divisor 3,.divisor 73,.divisor 3140157964287,.listed,.divisor 3,.divisor 3,.divisor 7,.divisor 102896696173789183,.divisor 17,.divisor 24532484095,.divisor 17,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 3863,.divisor 3,.divisor 3,.divisor 5,.divisor 205793392347578367,.divisor 6280315928575,.divisor 1203685551840985874431,.divisor 1533280255]
private theorem audit80 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 80 10 5) cells80 = true := by decide +kernel
private def cells90 : List Witness := [.divisor 127,.divisor 3,.divisor 23,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 71,.divisor 411586784695156735,.divisor 89,.divisor 49064968191,.divisor 7,.divisor 7,.divisor 3,.divisor 449,.divisor 12560631857151,.divisor 73,.divisor 3,.divisor 3,.divisor 5,.divisor 823173569390313471,.divisor 5,.divisor 4814742207363943497727,.divisor 5,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 1404503,.divisor 3066560511,.divisor 3,.divisor 17,.divisor 1646347138780626943,.divisor 25121263714303,.divisor 98129936383,.divisor 17,.divisor 11447,.divisor 3,.divisor 79,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 3292694277561253887,.divisor 5,.divisor 19258968829455773990911,.divisor 5,.divisor 7,.divisor 3,.divisor 47,.divisor 50242527428607,.divisor 87359,.divisor 3,.divisor 3,.divisor 7,.divisor 6585388555122507775,.listed,.divisor 196259872767,.divisor 6133121023]
private theorem audit90 : checkAll (fun _ _ _ => 1) 5849 terms (segment 5849 90 10 5) cells90 = true := by decide +kernel
theorem prime_mem {p k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 100) (hi : i ≤ 5)
    (h : p+1=2^k*5849^i) (large : 2100 ≤ p) (ordinary : p ≠ 5849)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p)
    : p ∈ WitegPruneRow5849.cfg.terminals := by
  by_cases h10 : k ≤ 10
  · exact mem_of_checked audit0 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h20 : k ≤ 20
  · exact mem_of_checked audit10 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h30 : k ≤ 30
  · exact mem_of_checked audit20 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h40 : k ≤ 40
  · exact mem_of_checked audit30 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h50 : k ≤ 50
  · exact mem_of_checked audit40 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h60 : k ≤ 60
  · exact mem_of_checked audit50 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h70 : k ≤ 70
  · exact mem_of_checked audit60 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h80 : k ≤ 80
  · exact mem_of_checked audit70 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  by_cases h90 : k ≤ 90
  · exact mem_of_checked audit80 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
  exact mem_of_checked audit90 (mem_segment (by omega) (by omega) hi h) large ordinary prime (fun _ _ => rfl)
#print axioms audit0
#print axioms audit10
#print axioms audit20
#print axioms audit30
#print axioms audit40
#print axioms audit50
#print axioms audit60
#print axioms audit70
#print axioms audit80
#print axioms audit90
#print axioms prime_mem
end
end WitegCatalog5849
