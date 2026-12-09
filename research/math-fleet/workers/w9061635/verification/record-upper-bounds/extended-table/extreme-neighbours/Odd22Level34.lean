import SparseSideWindows

namespace WilsonCRT
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem even_extension_card {x : ℕ} (odd : x%2=1) :
    (2*x).primeFactors.card=x.primeFactors.card+1 := by
  have pos : x ≠ 0 := by omega
  have no : 2 ∉ x.primeFactors := fun h => by
    have div := (Nat.mem_primeFactors.mp h).2.1
    omega
  rw [Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) pos,Nat.prime_two.primeFactors]
  simpa only [Finset.singleton_union] using Finset.card_insert_of_notMem no

theorem odd22_in_nine {x : ℕ} (odd : x%2=1) (cap : x ≤ 167794296636709341357863056769895) (overshoot : 22 ≤ x.primeFactors.card) :
    x ∈ ({133532257844637925677812008996395,143185192146659944401509262658785,156055771216022636033105600875305,162491060750703981848903769983565,165708705518044654756802854537695,150435075293326270700319858236445,163957329252276946718326137628485,162799602029764046374318750694235,167385506312292611060919278882805}:Finset ℕ) := by
  let X : Finset ℕ := {133532257844637925677812008996395,143185192146659944401509262658785,156055771216022636033105600875305,162491060750703981848903769983565,165708705518044654756802854537695,150435075293326270700319858236445,163957329252276946718326137628485,162799602029764046374318750694235,167385506312292611060919278882805}
  let doubled : Finset ℕ := {267064515689275851355624017992790,286370384293319888803018525317570,312111542432045272066211201750610,324982121501407963697807539967130,331417411036089309513605709075390,300870150586652541400639716472890,327914658504553893436652275256970,325599204059528092748637501388470,334771012624585222121838557765610}
  have size := even_extension_card odd
  have belongs := member_of_sparse_prime_window (k:=23) (H:=335588593273418682715726113539790) (lo:=79) (mid:=83)
    (hi:=89) (f:=70) (u:=104) (j:=4) doubled (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega : 0 < 2*x) (by omega) (by omega)
  have image : doubled=X.image (fun y => 2*y) := by decide +kernel
  rw [image] at belongs
  obtain ⟨y,hy,eq⟩ := mem_image.mp belongs
  have same : y=x := by omega
  exact same ▸ hy

private theorem below_133532257844637925677812008996394 : (133532257844637925677812008996394:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=74498) (R:=1792427418784905979728476053) (t:=541)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_133532257844637925677812008996396 : (133532257844637925677812008996396:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=596) (R:=224047412491003231003040283551) (t:=863)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_143185192146659944401509262658784 : (143185192146659944401509262658784:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=32) (R:=4474537254583123262547164458087) (t:=613)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_143185192146659944401509262658786 : (143185192146659944401509262658786:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=194) (R:=738068000755979094853140529169) (t:=971)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_156055771216022636033105600875304 : (156055771216022636033105600875304:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=808) (R:=193138330712899302021170298113) (t:=853)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_156055771216022636033105600875306 : (156055771216022636033105600875306:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=218) (R:=715852161541388238683970646217) (t:=971)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_162491060750703981848903769983564 : (162491060750703981848903769983564:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=4) (R:=40622765187675995462225942495891) (t:=751)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_162491060750703981848903769983566 : (162491060750703981848903769983566:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=2) (R:=81245530375351990924451884991783) (t:=797)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_165708705518044654756802854537694 : (165708705518044654756802854537694:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=1082) (R:=153150374785623525653237388667) (t:=829)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_165708705518044654756802854537696 : (165708705518044654756802854537696:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=32) (R:=5178397047438895461150089204303) (t:=631)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_150435075293326270700319858236444 : (150435075293326270700319858236444:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=316) (R:=476060364852298325001012209609) (t:=929)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_150435075293326270700319858236446 : (150435075293326270700319858236446:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=2) (R:=75217537646663135350159929118223) (t:=797)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_163957329252276946718326137628484 : (163957329252276946718326137628484:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=4) (R:=40989332313069236679581534407121) (t:=751)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_163957329252276946718326137628486 : (163957329252276946718326137628486:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=2) (R:=81978664626138473359163068814243) (t:=797)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_162799602029764046374318750694234 : (162799602029764046374318750694234:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=2) (R:=81399801014882023187159375347117) (t:=797)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_162799602029764046374318750694236 : (162799602029764046374318750694236:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=4) (R:=40699900507441011593579687673559) (t:=751)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_167385506312292611060919278882804 : (167385506312292611060919278882804:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=4) (R:=41846376578073152765229819720701) (t:=751)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem below_167385506312292611060919278882806 : (167385506312292611060919278882806:ℕ).primeFactors.card < 12 :=
  factor_count_of_cutoff (A:=2) (R:=83692753156146305530459639441403) (t:=809)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem every_odd_extreme_has_sparse_neighbours {x : ℕ} (odd : x%2=1) (cap : x ≤ 167794296636709341357863056769895)
    (overshoot : 22 ≤ x.primeFactors.card) :
    (x-1).primeFactors.card < 12 ∧ (x+1).primeFactors.card < 12 := by
  have member := odd22_in_nine odd cap overshoot
  simp only [mem_insert,mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨below_133532257844637925677812008996394,below_133532257844637925677812008996396⟩
  · exact ⟨below_143185192146659944401509262658784,below_143185192146659944401509262658786⟩
  · exact ⟨below_156055771216022636033105600875304,below_156055771216022636033105600875306⟩
  · exact ⟨below_162491060750703981848903769983564,below_162491060750703981848903769983566⟩
  · exact ⟨below_165708705518044654756802854537694,below_165708705518044654756802854537696⟩
  · exact ⟨below_150435075293326270700319858236444,below_150435075293326270700319858236446⟩
  · exact ⟨below_163957329252276946718326137628484,below_163957329252276946718326137628486⟩
  · exact ⟨below_162799602029764046374318750694234,below_162799602029764046374318750694236⟩
  · exact ⟨below_167385506312292611060919278882804,below_167385506312292611060919278882806⟩

/-- No odd side in the complete interval can have 23 prime factors,
since adjoining the prime 2 would exceed the 24th primorial. -/
private theorem odd_card_at_most_22 {x : ℕ} (odd : x%2=1) (within : x ≤ 167794296636709341357863056769895) :
    x.primeFactors.card ≤ 22 := by
  by_contra! many
  have twice := even_extension_card odd
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (show 24 ≤ (2*x).primeFactors.card by omega)
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp (sub hp)).1
  have low := prime_prefix_le 89 S (by rw [card]; decide +kernel) prime
  have div := (Finset.prod_dvd_prod_of_subset S _ id sub).trans (2*x).prod_primeFactors_dvd
  have bound := Nat.le_of_dvd (by omega : 0 < 2*x) div
  have huge : 2*167794296636709341357863056769895 < (∏p ∈ (range (89+1)).filter Nat.Prime,p) := by decide +kernel
  omega

/-- In every level-34 witness up to the known record upper bound, the odd
side has at most 21 distinct prime factors. This eliminates an entire
parity split beyond the ordinary single-side primorial estimate. -/
theorem level34_odd_side_at_most_21 {m : ℕ} (pos : 1 ≤ m) (within : m ≤ 167794296636709341357863056769894)
    (many : 34 ≤ (m*(m+1)).primeFactors.card) :
    (m%2=1 → m.primeFactors.card ≤ 21) ∧ ((m+1)%2=1 → (m+1).primeFactors.card ≤ 21) := by
  have union := Finset.card_union_le m.primeFactors (m+1).primeFactors
  rw [←Nat.primeFactors_mul (by omega : m ≠ 0) (by omega : m+1 ≠ 0)] at union
  constructor
  · intro odd
    by_contra! overshoot
    have maxCard := odd_card_at_most_22 odd (by omega)
    have fewer := (every_odd_extreme_has_sparse_neighbours odd (by omega) overshoot).2
    omega
  · intro odd
    by_contra! overshoot
    have maxCard := odd_card_at_most_22 odd (by omega)
    have fewer := (every_odd_extreme_has_sparse_neighbours odd (by omega) overshoot).1
    rw [Nat.add_sub_cancel] at fewer
    omega

#print axioms level34_odd_side_at_most_21

#print axioms odd22_in_nine
#print axioms every_odd_extreme_has_sparse_neighbours
end WilsonCRT
