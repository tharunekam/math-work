import Red135Witness
import H4Boundary139

/-! Fourteen eight-red masks force an original blue 17-AP at the right edge. -/
namespace Green17SuffixEight
open Green17Prefix204 Green17Long69 Green17Tight139

def width : Nat → Nat
  | 0 => 35
  | 1 => 35
  | 2 => 36
  | 3 => 56
  | 4 => 35
  | 5 => 39
  | 6 => 36
  | 7 => 38
  | 8 => 37
  | 9 => 39
  | 10 => 38
  | 11 => 39
  | 12 => 37
  | 13 => 41
  | _ => 0

def sites : Nat → List Nat
  | 0 => [0,1,4,5,13,14,16,17]
  | 1 => [0,1,3,4,13,14,16,17]
  | 2 => [0,1,4,5,14,15,17,18]
  | 3 => [0,21,22,25,34,35,37,38]
  | 4 => [0,1,4,5,12,13,16,17]
  | 5 => [0,4,5,9,16,17,20,21]
  | 6 => [0,1,4,5,13,14,17,18]
  | 7 => [0,3,4,7,15,16,19,20]
  | 8 => [0,1,4,5,14,15,18,19]
  | 9 => [0,3,4,7,16,17,20,21]
  | 10 => [0,1,4,5,15,16,19,20]
  | 11 => [0,1,4,5,16,17,20,21]
  | 12 => [0,2,3,5,14,16,17,19]
  | 13 => [0,3,4,7,16,19,20,23]
  | _ => []

def pairs : Nat → List (Nat × Nat)
  | 0 => [(14,16),(13,16),(14,17),(5,13),(4,13),(5,14),(4,14),(1,13),(0,13),(1,14),(0,14),(5,17),(4,17),(1,16),(0,16),(1,17),(0,17)]
  | 1 => [(14,16),(13,16),(14,17),(13,17),(4,13),(3,13),(4,14),(1,13),(0,13),(1,14),(0,14),(3,16),(4,17),(1,16),(0,16),(1,17),(0,17)]
  | 2 => [(15,17),(14,17),(15,18),(14,18),(5,14),(4,14),(5,15),(4,15),(1,14),(0,14),(1,15),(0,15),(5,18),(4,18),(1,17),(0,17),(1,18)]
  | 3 => [(35,37),(34,37),(35,38),(0,21),(25,34),(0,22),(25,35),(22,34),(21,34),(22,35),(21,35),(0,25),(25,38),(22,37),(21,37),(22,38),(21,38)]
  | 4 => [(16,17),(5,12),(4,12),(5,13),(4,13),(1,12),(0,12),(1,13),(0,13),(5,16),(4,16),(5,17),(4,17),(1,16),(0,16),(1,17),(0,17)]
  | 5 => [(20,21),(9,16),(16,20),(9,17),(16,21),(5,16),(4,16),(5,17),(4,17),(9,20),(0,16),(9,21),(0,17),(5,20),(4,20),(5,21),(4,21)]
  | 6 => [(17,18),(14,17),(5,13),(4,13),(5,14),(4,14),(1,13),(0,13),(1,14),(0,14),(5,17),(4,17),(5,18),(4,18),(1,17),(0,17),(1,18)]
  | 7 => [(19,20),(16,19),(7,15),(16,20),(7,16),(4,15),(3,15),(4,16),(3,16),(0,15),(7,19),(0,16),(7,20),(4,19),(3,19),(4,20),(3,20)]
  | 8 => [(18,19),(15,18),(14,18),(5,14),(4,14),(5,15),(4,15),(1,14),(0,14),(1,15),(0,15),(5,18),(4,18),(5,19),(4,19),(1,18),(0,18)]
  | 9 => [(20,21),(17,20),(16,20),(7,16),(16,21),(7,17),(4,16),(3,16),(4,17),(3,17),(0,16),(7,20),(0,17),(7,21),(4,20),(3,20),(4,21)]
  | 10 => [(19,20),(16,19),(15,19),(16,20),(5,15),(4,15),(5,16),(4,16),(1,15),(0,15),(1,16),(0,16),(5,19),(4,19),(5,20),(4,20),(1,19)]
  | 11 => [(20,21),(17,20),(16,20),(17,21),(16,21),(5,16),(4,16),(5,17),(4,17),(1,16),(0,16),(1,17),(0,17),(5,20),(4,20),(5,21),(4,21)]
  | 12 => [(14,17),(17,19),(16,19),(5,14),(14,19),(3,14),(2,14),(5,16),(0,14),(3,16),(2,16),(3,17),(0,16),(5,19),(0,17),(3,19),(2,19)]
  | 13 => [(16,20),(7,16),(20,23),(19,23),(4,16),(3,16),(16,23),(7,19),(0,16),(7,20),(4,19),(3,19),(4,20),(3,20),(0,19),(7,23),(0,20)]
  | _ => []

def below : Nat → Nat
  | 0 => 221235
  | 1 => 221211
  | 2 => 442419
  | 3 => 463896330241
  | 4 => 208947
  | 5 => 3342897
  | 6 => 417843
  | 7 => 1671321
  | 8 => 835635
  | 9 => 3342489
  | 10 => 1671219
  | 11 => 3342387
  | 12 => 737325
  | 13 => 10027161
  | _ => 0

def deletion : Nat → Nat → Nat
  | 0,0 => 17180090418
  | 0,1 => 8590155825
  | 0,4 => 1073963043
  | 0,5 => 537092115
  | 0,13 => 67321907
  | 0,14 => 16982067
  | 0,16 => 4295122995
  | 0,17 => 8590024755
  | 1,0 => 17180090394
  | 1,1 => 8590155801
  | 1,3 => 537092115
  | 1,4 => 1073963019
  | 1,13 => 67321883
  | 1,14 => 134422555
  | 1,16 => 4295122971
  | 1,17 => 8590024731
  | 2,0 => 17180311602
  | 2,1 => 34360180785
  | 2,4 => 4295409699
  | 2,5 => 2147926035
  | 2,14 => 268861491
  | 2,15 => 67518515
  | 2,17 => 17180180531
  | 2,18 => 4295147571
  | 3,0 => 1126363803158528
  | 3,21 => 36029260913442825
  | 3,22 => 18014862401601601
  | 3,25 => 2252263676448769
  | 3,34 => 141184204800257
  | 3,35 => 281904513286657
  | 3,37 => 9007525712101409
  | 3,38 => 18014587527888913
  | 4,0 => 17180078130
  | 4,1 => 8590143537
  | 4,4 => 1073950755
  | 4,5 => 537079827
  | 4,12 => 16982067
  | 4,13 => 67309619
  | 4,16 => 4295110707
  | 4,17 => 8590012467
  | 5,0 => 17183212080
  | 5,4 => 274881249825
  | 5,5 => 137442296337
  | 5,9 => 8593276977
  | 5,16 => 4298244657
  | 5,17 => 17183081009
  | 5,20 => 68721771057
  | 5,21 => 137440199217
  | 6,0 => 17180287026
  | 6,1 => 34360156209
  | 6,4 => 4295385123
  | 6,5 => 2147901459
  | 6,13 => 67518515
  | 6,14 => 268836915
  | 6,17 => 17180155955
  | 6,18 => 4295122995
  | 7,0 => 4296638616
  | 7,3 => 137440624785
  | 7,4 => 68721148041
  | 7,7 => 8591605785
  | 7,15 => 1075380377
  | 7,16 => 4296573081
  | 7,19 => 34360885401
  | 7,20 => 68720099481
  | 8,0 => 68720312370
  | 8,1 => 34360574001
  | 8,4 => 17180704803
  | 8,5 => 8590770195
  | 8,14 => 269254707
  | 8,15 => 1074544691
  | 8,18 => 68720050227
  | 8,19 => 17180180531
  | 9,0 => 17183211672
  | 9,3 => 137442295953
  | 9,4 => 274881249417
  | 9,7 => 34363080729
  | 9,16 => 4298244249
  | 9,17 => 17183080601
  | 9,20 => 137441247385
  | 9,21 => 34360983705
  | 10,0 => 4296638514
  | 10,1 => 137440624689
  | 10,4 => 68721147939
  | 10,5 => 34361409555
  | 10,15 => 1075380275
  | 10,16 => 4296572979
  | 10,19 => 137440100403
  | 10,20 => 68720099379
  | 11,0 => 17183211570
  | 11,1 => 8593276977
  | 11,4 => 274881249315
  | 11,5 => 137442295827
  | 11,16 => 4298244147
  | 11,17 => 17183080499
  | 11,20 => 68721770547
  | 11,21 => 137440198707
  | 12,0 => 17180606508
  | 12,2 => 68720214057
  | 12,3 => 34360475685
  | 12,5 => 8590671885
  | 12,14 => 269156397
  | 12,16 => 1074413613
  | 12,17 => 17180475437
  | 12,19 => 8590147629
  | 13,0 => 1099521654936
  | 13,3 => 137448980625
  | 13,4 => 68729503881
  | 13,7 => 549765840921
  | 13,16 => 4304928921
  | 13,19 => 274887409817
  | 13,20 => 1099520606361
  | 13,23 => 1075380377
  | _,_ => 0

def pairTest (k j : Nat) : Bool :=
  let a := ((pairs k)[j]!).1
  let b := ((pairs k)[j]!).2
  decide (a<b ∧ a∈sites k ∧ b∈sites k ∧ b+(b-a)=width k-17+j)

def geometric (k : Nat) : Bool :=
  decide (17≤width k) && (List.range 17).all (pairTest k)

def witnessed (k : Nat) : Bool :=
  (Green17Red135.validColor (width k-1) (below k) && (sites k).all (fun j => (below k).testBit j)) &&
  (sites k).all (fun i =>
    Green17Red135.validColor (width k) (deletion k i) && (!((deletion k i).testBit i) &&
    (sites k).all (fun j => decide (j=i) || (deletion k i).testBit j)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check_0 : (geometric 0 && witnessed 0)=true := by decide +kernel
theorem check_1 : (geometric 1 && witnessed 1)=true := by decide +kernel
theorem check_2 : (geometric 2 && witnessed 2)=true := by decide +kernel
theorem check_3 : (geometric 3 && witnessed 3)=true := by decide +kernel
theorem check_4 : (geometric 4 && witnessed 4)=true := by decide +kernel
theorem check_5 : (geometric 5 && witnessed 5)=true := by decide +kernel
theorem check_6 : (geometric 6 && witnessed 6)=true := by decide +kernel
theorem check_7 : (geometric 7 && witnessed 7)=true := by decide +kernel
theorem check_8 : (geometric 8 && witnessed 8)=true := by decide +kernel
theorem check_9 : (geometric 9 && witnessed 9)=true := by decide +kernel
theorem check_10 : (geometric 10 && witnessed 10)=true := by decide +kernel
theorem check_11 : (geometric 11 && witnessed 11)=true := by decide +kernel
theorem check_12 : (geometric 12 && witnessed 12)=true := by decide +kernel
theorem check_13 : (geometric 13 && witnessed 13)=true := by decide +kernel

theorem checked (k : Nat) (hk : k<14) : (geometric k && witnessed k)=true := by
  have domain : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 := by omega
  rcases domain with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13

theorem exclusion (k : Nat) (hk : k<14) (f : Nat → Bool) (m : Coloring (width k) f) :
    ∃ i ∈ sites k, f i=false := by
  by_contra no
  have seed (i : Nat) (hi : i∈sites k) : f i=true := by
    cases bit : f i
    · exact False.elim (no ⟨i,hi,bit⟩)
    · rfl
  have geom := (Bool.and_eq_true.mp (checked k hk)).1
  obtain ⟨big,ps⟩ := Bool.and_eq_true.mp geom
  have room : 17≤width k := of_decide_eq_true big
  obtain ⟨j,hj,r⟩ := m.hit (width k-17) 1 (by decide) (by omega)
  let a := ((pairs k)[j]!).1
  let b := ((pairs k)[j]!).2
  have h := of_decide_eq_true (List.all_eq_true.mp ps j (List.mem_range.mpr hj))
  change a<b ∧ a∈sites k ∧ b∈sites k ∧ b+(b-a)=width k-17+j at h
  obtain ⟨ab,ha,hb,con⟩ := h
  have next := m.free a (b-a) (by omega) (by omega) (seed a ha)
  apply next
  · simpa only [show a+(b-a)=b by omega] using seed b hb
  · simpa only [Nat.mul_one,show a+2*(b-a)=width k-17+j by omega] using r

theorem sharp_and_irredundant (k : Nat) (hk : k<14) :
    (∃ f : Nat → Bool, Coloring (width k-1) f ∧ ∀ j∈sites k, f j=true) ∧
    (∀ i ∈ sites k, ∃ f : Nat → Bool,
      Coloring (width k) f ∧ f i=false ∧ ∀ j∈sites k, j≠i → f j=true) := by
  have valid := (Bool.and_eq_true.mp (checked k hk)).2
  obtain ⟨base,each⟩ := Bool.and_eq_true.mp valid
  obtain ⟨shape,placed⟩ := Bool.and_eq_true.mp base
  constructor
  · exact ⟨fun i => (below k).testBit i,Green17Red135.color_of_valid _ _ shape,List.all_eq_true.mp placed⟩
  · intro i hi
    obtain ⟨shape,colors⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp each i hi)
    obtain ⟨blue,rest⟩ := Bool.and_eq_true.mp colors
    refine ⟨fun j => (deletion k i).testBit j,Green17Red135.color_of_valid _ _ shape,?_,?_⟩
    · simpa using blue
    · intro j hj neq
      have b := List.all_eq_true.mp rest j hj
      simpa [neq] using b

theorem affine (n : Nat) (f : Nat → Bool) (m : Original278 f) (s q : Nat) (pos : 0<q)
    (fit : s+(n-1)*q<278) : Coloring n (fun j => f (s+q*j)) where
  free a d dp lim x y z := by
    have b := Nat.mul_le_mul_left q (show a+2*d≤n-1 by omega)
    have lim' : s+q*a+2*(q*d)<278 := by
      rw [Nat.mul_add,show q*(2*d)=2*(q*d) by ac_rfl] at b
      rw [Nat.mul_comm (n-1) q] at fit
      omega
    apply m.free (s+q*a) (q*d) (Nat.mul_pos pos dp) lim' x
    · simpa only [Nat.mul_add,Nat.add_assoc] using y
    · simpa only [Nat.mul_add,Nat.mul_left_comm q 2 d,Nat.add_assoc] using z
  hit a d dp lim := by
    have b := Nat.mul_le_mul_left q (show a+16*d≤n-1 by omega)
    have lim' : s+q*a+16*(q*d)<278 := by
      rw [Nat.mul_add,show q*(16*d)=16*(q*d) by ac_rfl] at b
      rw [Nat.mul_comm (n-1) q] at fit
      omega
    obtain ⟨j,hj,red⟩ := m.hit (s+q*a) (q*d) (Nat.mul_pos pos dp) lim'
    refine ⟨j,hj,?_⟩
    simpa only [Nat.mul_add,Nat.mul_left_comm j q d,Nat.add_assoc] using red

theorem reverse (n : Nat) (f : Nat → Bool) (m : Coloring n f) : Coloring n (fun i => f (n-1-i)) where
  free a d pos inside x y z := by
    apply m.free (n-1-(a+2*d)) d pos (by omega) z
    · simpa only [show n-1-(a+2*d)+d=n-1-(a+d) by omega] using y
    · simpa only [show n-1-(a+2*d)+2*d=n-1-a by omega] using x
  hit a d pos inside := by
    obtain ⟨j,lt,red⟩ := m.hit (n-1-(a+16*d)) d pos (by omega)
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    have sub := Nat.sub_mul 16 j d
    refine ⟨16-j,by omega,?_⟩
    simpa only [show n-1-(a+(16-j)*d)=n-1-(a+16*d)+j*d by omega] using red

theorem original_20597 (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (k s q : Nat) (index : k<14) (stride : 0<q)
    (fit : s+(width k-1)*q<278) :
    (∃ j∈sites k, Green17Dyadic.extend139 r (s+q*j)=false) ∧
    (∃ j∈sites k, Green17Dyadic.extend139 r (s+q*(width k-1-j))=false) := by
  let f := Green17Dyadic.extend139 r
  have model := affine (width k) f (Green17Dyadic.original139 r hr hb) s q stride fit
  exact ⟨exclusion k index _ model,exclusion k index _ (reverse _ _ model)⟩

#print axioms sharp_and_irredundant
#print axioms original_20597
end Green17SuffixEight
