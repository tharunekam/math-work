prelude
import Init.ByCases
import WitegTerminalWitness
import WitegPruneRow7901
import WitegDonorFilter
namespace WitegCatalog7901
noncomputable section
open WitegTerminalWitness
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private def terms : List Nat := [8191,131071,505663,524287,2147483647,8483634151423,523665573675007,7793961260983201,31175845043932807,33514596715200511,2305843009213693951,130760971571147552325631,8368702180553443348840447,9327854395288266708353023,35986024207603806280613887,618970019642690137449562111,36849688788586297631348621311,8985825543860231590864610920497151,2385095812043737805498658463630229503,2472940753355562600005696764214509567]
private def cells0 : List Witness := [.outside,.divisor 3,.divisor 7,.divisor 3,.listed,.divisor 3,.outside,.divisor 11,.divisor 15801,.divisor 29,.divisor 124851601,.divisor 17,.outside,.divisor 3,.divisor 281,.divisor 15801,.listed,.divisor 3,.outside,.divisor 5,.divisor 31603,.divisor 5,.divisor 15801,.divisor 5,.outside,.divisor 3,.divisor 47,.divisor 3,.divisor 7,.divisor 15801,.outside,.listed,.divisor 63207,.divisor 31603,.divisor 499406407,.divisor 887,.outside,.divisor 3,.divisor 7,.divisor 3,.divisor 31,.divisor 3,.outside,.divisor 5,.divisor 126415,.divisor 5,.divisor 31603,.divisor 5,.outside,.divisor 3,.divisor 113,.divisor 63207,.divisor 599,.divisor 3,.outside,.divisor 17,.divisor 252831,.fermat 2,.divisor 1997625631,.divisor 31603]
private theorem audit0 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 0 10 5) cells0 = true := by decide +kernel
private def cells10 : List Witness := [.outside,.divisor 3,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 505663,.divisor 126415,.divisor 63207,.divisor 5,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 89,.divisor 3,.divisor 3,.divisor 13,.divisor 1011327,.divisor 17,.divisor 7990502527,.divisor 107,.divisor 7,.divisor 3,.divisor 199,.divisor 252831,.divisor 23,.divisor 63207,.divisor 3,.divisor 5,.divisor 2022655,.divisor 5,.divisor 126415,.divisor 5,.listed,.divisor 3,.divisor 2857,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 17,.divisor 4045311,.divisor 505663,.divisor 31962010111,.divisor 17,.listed,.divisor 3,.divisor 7,.divisor 3,.fermat 2,.divisor 3,.divisor 3,.divisor 5,.divisor 8090623,.divisor 5,.divisor 252831,.divisor 126415]
private theorem audit10 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 10 10 5) cells10 = true := by decide +kernel
private def cells20 : List Witness := [.divisor 7,.divisor 3,.divisor 31,.divisor 1011327,.divisor 4409,.divisor 3,.divisor 3,.divisor 11,.divisor 16181247,.divisor 17,.divisor 127848040447,.divisor 13,.divisor 47,.divisor 3,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 32362495,.divisor 2022655,.divisor 505663,.divisor 5,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.listed,.divisor 252831,.divisor 3,.divisor 13,.divisor 64724991,.divisor 11,.divisor 511392161791,.divisor 17,.divisor 7,.divisor 3,.divisor 577,.divisor 4045311,.divisor 31,.divisor 3,.divisor 3,.divisor 5,.divisor 129449983,.divisor 5,.divisor 1011327,.divisor 5,.divisor 233,.divisor 3,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.listed,.divisor 258899967,.divisor 8090623,.divisor 2045568647167,.divisor 505663]
private theorem audit20 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 20 10 5) cells20 = true := by decide +kernel
private def cells30 : List Witness := [.listed,.divisor 3,.divisor 7,.divisor 3,.listed,.divisor 3,.divisor 3,.divisor 5,.divisor 517799935,.divisor 5,.divisor 2022655,.divisor 5,.divisor 7,.divisor 3,.divisor 1759,.divisor 16181247,.divisor 47,.divisor 3,.divisor 3,.divisor 17,.divisor 1035599871,.divisor 317,.divisor 8182274588671,.divisor 13,.divisor 31,.divisor 3,.divisor 23,.divisor 3,.divisor 7,.divisor 1011327,.divisor 3,.divisor 5,.divisor 2071199743,.divisor 32362495,.divisor 4045311,.divisor 5,.divisor 223,.divisor 3,.divisor 7,.divisor 3,.divisor 23,.divisor 3,.divisor 3,.divisor 13,.divisor 4142399487,.divisor 17,.divisor 32729098354687,.divisor 23,.divisor 7,.divisor 3,.divisor 79,.divisor 64724991,.divisor 79,.divisor 3,.divisor 3,.divisor 5,.divisor 8284798975,.divisor 5,.divisor 8090623,.divisor 2022655]
private theorem audit30 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 30 10 5) cells30 = true := by decide +kernel
private def cells40 : List Witness := [.fermat 3,.divisor 3,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 11,.divisor 16569597951,.divisor 129449983,.divisor 130916393418751,.divisor 17,.divisor 431,.divisor 3,.divisor 7,.divisor 3,.divisor 2399,.divisor 3,.divisor 3,.divisor 5,.divisor 33139195903,.divisor 5,.divisor 16181247,.divisor 5,.divisor 7,.divisor 3,.divisor 71,.divisor 258899967,.divisor 191,.divisor 4045311,.divisor 3,.fermat 2,.divisor 66278391807,.divisor 11,.divisor 523665573675007,.divisor 13,.divisor 2351,.divisor 3,.fermat 2,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 132556783615,.divisor 517799935,.divisor 32362495,.divisor 5,.divisor 127,.divisor 3,.divisor 7,.divisor 3,.fermat 2,.divisor 3,.divisor 3,.divisor 13,.divisor 265113567231,.divisor 71,.divisor 2094662294700031,.divisor 8090623]
private theorem audit40 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 40 10 5) cells40 = true := by decide +kernel
private def cells50 : List Witness := [.divisor 7,.divisor 3,.divisor 31,.divisor 1035599871,.fermat 2,.divisor 3,.divisor 3,.divisor 5,.divisor 530227134463,.divisor 5,.divisor 64724991,.divisor 5,.divisor 6361,.divisor 3,.divisor 1753,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 349,.divisor 1060454268927,.divisor 2071199743,.divisor 8378649178800127,.divisor 269,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 71,.divisor 16181247,.divisor 3,.divisor 5,.divisor 2120908537855,.divisor 5,.divisor 129449983,.divisor 5,.divisor 7,.divisor 3,.divisor 23,.divisor 4142399487,.divisor 31,.divisor 3,.divisor 3,.divisor 17,.divisor 4241817075711,.divisor 23,.divisor 33514596715200511,.divisor 13,.fermat 3,.divisor 3,.listed,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 8483634151423,.divisor 8284798975,.divisor 258899967,.divisor 32362495]
private theorem audit50 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 50 10 5) cells50 = true := by decide +kernel
private def cells60 : List Witness := [.listed,.divisor 3,.divisor 7,.divisor 3,.listed,.divisor 3,.divisor 3,.divisor 11,.divisor 16967268302847,.divisor 17,.divisor 134058386860802047,.divisor 83,.divisor 7,.divisor 3,.fermat 2,.divisor 16569597951,.divisor 1601,.divisor 3,.divisor 3,.divisor 5,.divisor 33934536605695,.divisor 5,.divisor 517799935,.divisor 5,.divisor 31,.divisor 3,.divisor 113,.divisor 3,.divisor 7,.divisor 64724991,.divisor 3,.divisor 17,.divisor 67869073211391,.divisor 33139195903,.divisor 536233547443208191,.divisor 17,.fermat 3,.divisor 3,.divisor 7,.divisor 3,.divisor 31,.divisor 3,.divisor 3,.divisor 5,.divisor 135738146422783,.divisor 5,.divisor 1035599871,.divisor 5,.divisor 7,.divisor 3,.listed,.divisor 66278391807,.fermat 2,.divisor 3,.divisor 3,.listed,.divisor 271476292845567,.divisor 17,.divisor 2144934189772832767,.divisor 129449983]
private theorem audit60 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 60 10 5) cells60 = true := by decide +kernel
private def cells70 : List Witness := [.fermat 3,.divisor 3,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 542952585691135,.divisor 132556783615,.divisor 2071199743,.divisor 5,.divisor 439,.divisor 3,.divisor 7,.divisor 3,.divisor 167,.divisor 3,.divisor 3,.divisor 13,.divisor 1085905171382271,.divisor 3943,.divisor 8579736759091331071,.divisor 17,.divisor 7,.divisor 3,.divisor 103,.divisor 265113567231,.divisor 337,.divisor 258899967,.divisor 3,.divisor 5,.divisor 2171810342764543,.divisor 5,.divisor 4142399487,.divisor 5,.divisor 127,.divisor 3,.fermat 2,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 23,.divisor 4343620685529087,.divisor 530227134463,.divisor 34318947036365324287,.divisor 29,.divisor 2687,.divisor 3,.divisor 7,.divisor 3,.divisor 47,.divisor 3,.divisor 3,.divisor 5,.divisor 8687241371058175,.divisor 5,.divisor 8284798975,.divisor 517799935]
private theorem audit70 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 70 10 5) cells70 = true := by decide +kernel
private def cells80 : List Witness := [.divisor 7,.divisor 3,.divisor 31,.divisor 1060454268927,.divisor 23,.divisor 3,.divisor 3,.divisor 11,.divisor 17374482742116351,.listed,.divisor 137275788145461297151,.divisor 13,.divisor 167,.divisor 3,.fermat 2,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 5,.divisor 34748965484232703,.divisor 2120908537855,.divisor 16569597951,.divisor 5,.divisor 31,.divisor 3,.divisor 7,.divisor 3,.fermat 2,.divisor 1035599871,.divisor 3,.divisor 13,.divisor 69497930968465407,.divisor 11,.divisor 549103152581845188607,.divisor 599,.divisor 7,.divisor 3,.divisor 3881,.divisor 4241817075711,.divisor 31,.divisor 3,.divisor 3,.divisor 5,.divisor 138995861936930815,.divisor 5,.divisor 33139195903,.divisor 5,.listed,.divisor 3,.fermat 2,.divisor 3,.divisor 7,.divisor 3,.divisor 3,.divisor 17,.divisor 277991723873861631,.divisor 8483634151423,.divisor 2196412610327380754431,.divisor 2071199743]
private theorem audit80 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 80 10 5) cells80 = true := by decide +kernel
private def cells90 : List Witness := [.divisor 127,.divisor 3,.divisor 7,.divisor 3,.divisor 431,.divisor 3,.divisor 3,.divisor 5,.divisor 555983447747723263,.divisor 5,.divisor 66278391807,.divisor 5,.divisor 7,.divisor 3,.divisor 113,.divisor 16967268302847,.divisor 1063,.divisor 3,.divisor 3,.divisor 29,.divisor 1111966895495446527,.divisor 17,.divisor 8785650441309523017727,.divisor 13,.divisor 31,.divisor 3,.listed,.divisor 3,.divisor 7,.divisor 4142399487,.divisor 3,.divisor 5,.divisor 2223933790990893055,.divisor 33934536605695,.divisor 132556783615,.divisor 5,.fermat 3,.divisor 3,.divisor 7,.divisor 3,.divisor 31,.divisor 3,.divisor 3,.divisor 13,.divisor 4447867581981786111,.divisor 53,.divisor 35142601765238092070911,.divisor 17,.divisor 7,.divisor 3,.divisor 617,.divisor 67869073211391,.divisor 103,.divisor 3,.divisor 3,.divisor 5,.divisor 8895735163963572223,.divisor 5,.divisor 265113567231,.divisor 8284798975]
private theorem audit90 : checkAll WitegDonorFilter.powMod 7901 terms (segment 7901 90 10 5) cells90 = true := by decide +kernel
theorem prime_mem {p k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 100) (hi : i ≤ 5)
    (h : p+1=2^k*7901^i) (large : 2100 ≤ p) (ordinary : p ≠ 7901)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p)
    (fermat : ∀ a ∈ bases, WitegDonorFilter.powMod a (p-1) p=1)
    : p ∈ WitegPruneRow7901.cfg.terminals := by
  change p ∈ terms
  by_cases h10 : k ≤ 10
  · exact mem_of_checked audit0 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h20 : k ≤ 20
  · exact mem_of_checked audit10 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h30 : k ≤ 30
  · exact mem_of_checked audit20 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h40 : k ≤ 40
  · exact mem_of_checked audit30 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h50 : k ≤ 50
  · exact mem_of_checked audit40 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h60 : k ≤ 60
  · exact mem_of_checked audit50 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h70 : k ≤ 70
  · exact mem_of_checked audit60 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h80 : k ≤ 80
  · exact mem_of_checked audit70 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  by_cases h90 : k ≤ 90
  · exact mem_of_checked audit80 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
  exact mem_of_checked audit90 (mem_segment (by omega) (by omega) hi h) large ordinary prime fermat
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
end WitegCatalog7901
