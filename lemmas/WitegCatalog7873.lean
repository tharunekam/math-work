module
prelude
public import Init.ByCases
public import WitegTerminalWitness
public import WitegPruneRow7873
@[expose] public section
namespace WitegCatalog7873
noncomputable section
open WitegTerminalWitness
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private def terms : List Nat := [8191,62983,131071,524287,16123903,2147483647,31735874047,30736257983109127,2305843009213693951,31473928174703747071,136304541146135134207,558303400534569509715967,618970019642690137449562111,302058018029147855091500035153911087103]
private def cells0 : List Witness := [.outside,.divisor 5,.divisor 7,.divisor 11,.divisor 6287,.divisor 5,.outside,.divisor 3,.divisor 15745,.divisor 3,.divisor 123968257,.divisor 3,.outside,.listed,.divisor 23,.divisor 15745,.listed,.divisor 17,.outside,.divisor 3,.divisor 31491,.divisor 3,.divisor 15745,.divisor 3,.outside,.divisor 5,.divisor 31,.divisor 17,.divisor 7,.divisor 15745,.outside,.divisor 3,.divisor 62983,.divisor 31491,.divisor 495873031,.divisor 3,.outside,.divisor 11,.divisor 7,.divisor 5,.divisor 127,.divisor 643,.outside,.divisor 3,.divisor 125967,.divisor 3,.divisor 31491,.divisor 3,.outside,.divisor 5,.listed,.divisor 62983,.divisor 467377769,.divisor 5,.outside,.divisor 3,.divisor 251935,.divisor 3,.divisor 1983492127,.divisor 31491]
private theorem audit0 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 0 10 5) cells0 = true := by decide +kernel
private def cells10 : List Witness := [.outside,.listed,.divisor 3967,.divisor 5,.divisor 7,.divisor 17,.divisor 3,.divisor 3,.divisor 503871,.divisor 125967,.divisor 62983,.divisor 3,.listed,.divisor 5,.divisor 7,.divisor 17,.listed,.divisor 5,.divisor 3,.divisor 3,.divisor 1007743,.divisor 3,.divisor 7933968511,.divisor 3,.divisor 7,.divisor 17,.divisor 31,.divisor 251935,.divisor 31,.divisor 62983,.divisor 3,.divisor 3,.divisor 2015487,.divisor 3,.divisor 125967,.divisor 3,.listed,.divisor 5,.divisor 4177,.divisor 29,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 4030975,.divisor 503871,.divisor 31735874047,.divisor 3,.listed,.divisor 283,.divisor 7,.divisor 5,.divisor 3673,.divisor 17,.divisor 3,.divisor 3,.divisor 8061951,.divisor 3,.divisor 251935,.divisor 125967]
private theorem audit10 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 10 10 5) cells10 = true := by decide +kernel
private def cells20 : List Witness := [.divisor 7,.divisor 5,.divisor 127,.divisor 1007743,.divisor 127,.divisor 5,.divisor 3,.divisor 3,.divisor 16123903,.divisor 3,.divisor 126943496191,.divisor 3,.divisor 47,.divisor 17,.divisor 382727,.divisor 5,.divisor 7,.divisor 223,.divisor 3,.divisor 3,.divisor 32247807,.divisor 2015487,.divisor 503871,.divisor 3,.divisor 31,.divisor 5,.divisor 7,.divisor 233,.divisor 31,.divisor 251935,.divisor 3,.divisor 3,.divisor 64495615,.divisor 3,.divisor 507773984767,.divisor 3,.divisor 7,.divisor 11,.divisor 281,.divisor 4030975,.divisor 47,.divisor 17,.divisor 3,.divisor 3,.divisor 128991231,.divisor 3,.divisor 1007743,.divisor 3,.divisor 233,.divisor 5,.divisor 71,.divisor 17,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 257982463,.divisor 8061951,.divisor 2031095939071,.divisor 503871]
private theorem audit20 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 20 10 5) cells20 = true := by decide +kernel
private def cells30 : List Witness := [.listed,.divisor 17,.divisor 7,.divisor 5,.divisor 63645391,.divisor 12721,.divisor 3,.divisor 3,.divisor 515964927,.divisor 3,.divisor 2015487,.divisor 3,.divisor 7,.divisor 5,.divisor 753143,.divisor 16123903,.divisor 593,.divisor 5,.divisor 3,.divisor 3,.divisor 1031929855,.divisor 3,.divisor 8124383756287,.divisor 3,.divisor 31,.divisor 863,.divisor 31,.divisor 5,.divisor 7,.divisor 1007743,.divisor 3,.divisor 3,.divisor 2063859711,.divisor 32247807,.divisor 4030975,.divisor 3,.divisor 223,.divisor 5,.divisor 7,.divisor 17,.divisor 27919,.divisor 5,.divisor 3,.divisor 3,.divisor 4127719423,.divisor 3,.divisor 32497535025151,.divisor 3,.divisor 7,.divisor 17,.divisor 397897,.divisor 64495615,.divisor 23,.divisor 37,.divisor 3,.divisor 3,.divisor 8255438847,.divisor 3,.divisor 8061951,.divisor 2015487]
private theorem audit30 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 30 10 5) cells30 = true := by decide +kernel
private def cells40 : List Witness := [.divisor 13367,.divisor 5,.listed,.divisor 11,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 16510877695,.divisor 128991231,.divisor 129990140100607,.divisor 3,.divisor 431,.divisor 29,.divisor 7,.divisor 5,.divisor 113,.divisor 17,.divisor 3,.divisor 3,.divisor 33021755391,.divisor 3,.divisor 16123903,.divisor 3,.divisor 7,.divisor 5,.divisor 31,.divisor 257982463,.divisor 31,.divisor 4030975,.divisor 3,.divisor 3,.divisor 66043510783,.divisor 3,.divisor 519960560402431,.divisor 3,.divisor 2351,.divisor 11,.divisor 23,.divisor 5,.divisor 7,.divisor 29,.divisor 3,.divisor 3,.divisor 132087021567,.divisor 515964927,.divisor 32247807,.divisor 3,.divisor 127,.divisor 5,.divisor 7,.divisor 47,.divisor 127,.divisor 5,.divisor 3,.divisor 3,.divisor 264174043135,.divisor 3,.divisor 2079842241609727,.divisor 8061951]
private theorem audit40 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 40 10 5) cells40 = true := by decide +kernel
private def cells50 : List Witness := [.divisor 7,.divisor 37,.divisor 562663,.divisor 1031929855,.divisor 89767,.divisor 17,.divisor 3,.divisor 3,.divisor 528348086271,.divisor 3,.divisor 64495615,.divisor 3,.divisor 6361,.divisor 5,.listed,.divisor 17,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 1056696172543,.divisor 2063859711,.divisor 8319368966438911,.divisor 3,.divisor 31,.divisor 17,.divisor 7,.divisor 5,.divisor 31,.divisor 16123903,.divisor 3,.divisor 3,.divisor 2113392345087,.divisor 3,.divisor 128991231,.divisor 3,.divisor 7,.divisor 5,.divisor 79,.divisor 4127719423,.divisor 837929,.divisor 5,.divisor 3,.divisor 3,.divisor 4226784690175,.divisor 3,.divisor 33277475865755647,.divisor 3,.divisor 179951,.divisor 56911,.divisor 103,.divisor 5,.divisor 7,.divisor 17,.divisor 3,.divisor 3,.divisor 8453569380351,.divisor 8255438847,.divisor 257982463,.divisor 32247807]
private theorem audit50 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 50 10 5) cells50 = true := by decide +kernel
private def cells60 : List Witness := [.listed,.divisor 5,.divisor 7,.divisor 11,.divisor 23,.divisor 5,.divisor 3,.divisor 3,.divisor 16907138760703,.divisor 3,.divisor 133109903463022591,.divisor 3,.divisor 7,.divisor 17,.divisor 127,.divisor 16510877695,.divisor 127,.divisor 431,.divisor 3,.divisor 3,.divisor 33814277521407,.divisor 3,.divisor 515964927,.divisor 3,.divisor 31,.divisor 5,.divisor 31,.divisor 83,.divisor 7,.divisor 64495615,.divisor 3,.divisor 3,.divisor 67628555042815,.divisor 33021755391,.divisor 532439613852090367,.divisor 3,.divisor 193707721,.divisor 11,.divisor 7,.divisor 5,.divisor 103,.divisor 17,.divisor 3,.divisor 3,.divisor 135257110085631,.divisor 3,.divisor 1031929855,.divisor 3,.divisor 7,.divisor 5,.divisor 23,.divisor 66043510783,.divisor 551713,.divisor 5,.divisor 3,.divisor 3,.divisor 270514220171263,.divisor 3,.divisor 2129758455408361471,.divisor 128991231]
private theorem audit60 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 60 10 5) cells60 = true := by decide +kernel
private def cells70 : List Witness := [.divisor 228479,.divisor 17,.divisor 47,.divisor 5,.divisor 7,.divisor 67,.divisor 3,.divisor 3,.divisor 541028440342527,.divisor 132087021567,.divisor 2063859711,.divisor 3,.divisor 439,.divisor 5,.divisor 7,.divisor 29,.divisor 47,.divisor 5,.divisor 3,.divisor 3,.divisor 1082056880685055,.divisor 3,.divisor 8519033821633445887,.divisor 3,.divisor 7,.divisor 2591,.divisor 31,.divisor 264174043135,.divisor 31,.divisor 257982463,.divisor 3,.divisor 3,.divisor 2164113761370111,.divisor 3,.divisor 4127719423,.divisor 3,.divisor 127,.divisor 5,.divisor 127,.divisor 17,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 4328227522740223,.divisor 528348086271,.divisor 34076135286533783551,.divisor 3,.divisor 2687,.divisor 17,.divisor 7,.divisor 5,.divisor 607,.divisor 574507,.divisor 3,.divisor 3,.divisor 8656455045480447,.divisor 3,.divisor 8255438847,.divisor 515964927]
private theorem audit70 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 70 10 5) cells70 = true := by decide +kernel
private def cells80 : List Witness := [.divisor 7,.divisor 5,.divisor 1253839,.divisor 1056696172543,.divisor 42024001,.divisor 5,.divisor 3,.divisor 3,.divisor 17312910090960895,.divisor 3,.divisor 136304541146135134207,.divisor 3,.divisor 167,.divisor 8521,.divisor 3407,.divisor 5,.divisor 7,.divisor 17,.divisor 3,.divisor 3,.divisor 34625820181921791,.divisor 2113392345087,.divisor 16510877695,.divisor 3,.divisor 31,.divisor 5,.divisor 7,.divisor 17,.divisor 31,.divisor 1031929855,.divisor 3,.divisor 3,.divisor 69251640363843583,.divisor 3,.divisor 545218164584540536831,.divisor 3,.divisor 7,.divisor 11,.divisor 7509152663,.divisor 4226784690175,.divisor 1583,.divisor 1156783,.divisor 3,.divisor 3,.divisor 138503280727687167,.divisor 3,.divisor 33021755391,.divisor 3,.listed,.divisor 5,.divisor 27431,.listed,.divisor 7,.divisor 5,.divisor 3,.divisor 3,.divisor 277006561455374335,.divisor 8453569380351,.divisor 2180872658338162147327,.divisor 2063859711]
private theorem audit80 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 80 10 5) cells80 = true := by decide +kernel
private def cells90 : List Witness := [.divisor 127,.divisor 181,.divisor 7,.divisor 5,.divisor 127,.divisor 17,.divisor 3,.divisor 3,.divisor 554013122910748671,.divisor 3,.divisor 66043510783,.divisor 3,.divisor 7,.divisor 5,.divisor 26423,.divisor 16907138760703,.divisor 71,.divisor 5,.divisor 3,.divisor 3,.divisor 1108026245821497343,.divisor 3,.divisor 8723490633352648589311,.divisor 3,.divisor 31,.divisor 17,.divisor 31,.divisor 5,.divisor 7,.divisor 4127719423,.divisor 3,.divisor 3,.divisor 2216052491642994687,.divisor 33814277521407,.divisor 132087021567,.divisor 3,.divisor 11447,.divisor 5,.divisor 7,.divisor 76091,.divisor 32009,.divisor 5,.divisor 3,.divisor 3,.divisor 4432104983285989375,.divisor 3,.divisor 34893962533410594357247,.divisor 3,.divisor 7,.divisor 29,.divisor 71,.divisor 67628555042815,.divisor 113,.divisor 17,.divisor 3,.divisor 3,.divisor 8864209966571978751,.divisor 3,.divisor 264174043135,.divisor 8255438847]
private theorem audit90 : checkAll (fun _ _ _ => 1) 7873 terms (segment 7873 90 10 5) cells90 = true := by decide +kernel
theorem prime_mem {p k i : Nat} (hk : 1 ≤ k) (hK : k ≤ 100) (hi : i ≤ 5)
    (h : p+1=2^k*7873^i) (large : 2100 ≤ p) (ordinary : p ≠ 7873)
    (prime : ∀ d, d ∣ p → d=1 ∨ d=p)
    : p ∈ WitegPruneRow7873.cfg.terminals := by
  change p ∈ terms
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
end WitegCatalog7873
