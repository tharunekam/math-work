import PhysicalScorePages

namespace Erdos142Interval90.PhysicalExactness
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.TruthColumns Erdos142Interval90.SupersetPlanes
open Erdos142Interval90.PhysicalScore

private theorem mask_word (n w : Nat) (within : w < 2^n) : mask w.testBit 0 n = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<n
  · simp only [mask_testBit _ _ _ _ inside,Nat.zero_add]
  · have grow : 2^n ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) grow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le within grow)]

private theorem preceding_site (n w j : Nat) (within : w < 2^n) (inside : j<n)
    (selected : w.testBit j = true) :
    ∀ i < n, (w-2^j).testBit i = true → w.testBit i = true := by
  let s := fun i => if i=j then false else w.testBit i
  have next := SupersetPlanes.mask_insert s w.testBit 0 n j inside
    (fun i _ different => by simp [s,different]) (by simp [s]) (by simpa using selected)
  rw [mask_word n w within] at next
  have prior : w-2^j = mask s 0 n := by omega
  intro i room hit
  rw [prior,mask_testBit _ _ _ _ room,Nat.zero_add] at hit
  by_cases different : i=j
  · simp [s,different] at hit
  · simpa [s,different] using hit

theorem origin (n source k w : Nat) (room : k≤n) (within : w<2^n)
    (hit : (closure n source k).testBit w = true) :
    ∃ u < 2^n, source.testBit u = true ∧ ∀ i<n, u.testBit i = true → w.testBit i = true := by
  induction k generalizing w with
  | zero => exact ⟨w,within,hit,fun _ _ h=>h⟩
  | succ j ih =>
    simp only [closure,grow,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_shiftLeft,decide_eq_true_eq] at hit
    rcases hit with old | ⟨⟨_,previous⟩,col⟩
    · exact ih w (by omega) within old
    · have jn : j<n := by omega
      have set : w.testBit j = true := (column_get n j w jn within).symm.trans col
      obtain ⟨u,short,chosen,supported⟩ := ih (w-2^j) (by omega)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) within) previous
      exact ⟨u,short,chosen,fun i hi on=>preceding_site n w j within jn set i hi (supported i hi on)⟩

private theorem selection_sound (domain w k : Nat) (digits : List Nat)
    (hit : (select domain digits k).testBit w = true) :
    domain.testBit w = true ∧ value w digits = k := by
  induction digits generalizing k with
  | nil =>
    by_cases zero : k=0
    · simpa [select,value,zero] using hit
    · simp [select,zero] at hit
  | cons x xs ih =>
    have information : (select domain xs (k/2)).testBit w = true ∧ x.testBit w = decide (k%2=1) := by
      cases prior : (select domain xs (k/2)).testBit w <;> cases bit : x.testBit w <;>
        by_cases odd : k%2=1 <;> simp [select,odd,Nat.testBit_and,Nat.testBit_xor,prior,bit] at hit ⊢
    have rest := ih _ information.1
    refine ⟨rest.1,?_⟩
    rw [value,rest.2,information.2]
    by_cases odd : k%2=1 <;> simp [odd] <;> omega

private theorem row_blocks (n w a d : Nat) (rows : List (Nat × Nat)) (listed : (a,d)∈rows)
    (one : (column n a).testBit w=true) (two : (column n (a+d)).testBit w=true)
    (three : (column n (a+2*d)).testBit w=true) (four : (column n (a+3*d)).testBit w=true) :
    (blockers n rows).testBit w=true := by
  induction rows with
  | nil => simp at listed
  | cons row tail ih =>
    rcases row with ⟨b,e⟩
    rcases List.mem_cons.mp listed with same | later
    · cases same
      simp [blockers,Nat.testBit_or,Nat.testBit_and,one,two,three,four]
    · simp [blockers,Nat.testBit_or,ih later]

private theorem columns_count (w n a b : Nat) (inside : w<2^n) (room : a+b≤n) :
    ((List.range' a b).map (column n)).countP (fun c=>c.testBit w) = count w.testBit a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have next := ih (a+1) (by omega)
    simp only [List.range'_succ,List.map_cons,List.countP_cons,count,next,column_get n a w (by omega) inside] <;> omega

theorem valid_sound (n k w : Nat) (inside : w<2^n) (hit : (validMasks n k).testBit w=true) :
    Free w.testBit n ∧ count w.testBit 0 n=k := by
  let digits := populations ((List.range' 0 n).map (column n))
  let selected := select (2^(2^n)-1) digits k
  let banned := blockers n (apRows n)
  have facts : selected.testBit w=true ∧ banned.testBit w=false := by
    change (selected ^^^ (selected &&& banned)).testBit w=true at hit
    cases x : selected.testBit w <;> cases y : banned.testBit w <;>
      simp [Nat.testBit_xor,Nat.testBit_and,x,y] at hit ⊢
  have number := (selection_sound _ w k digits facts.1).2
  have total := (population_at w ((List.range' 0 n).map (column n))).trans
    (columns_count w n 0 n inside (by omega))
  refine ⟨?_,total.symm.trans number⟩
  intro a d pos last p0 p1 p2 p3
  have row : (a,d)∈apRows n := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩,?_⟩
    · exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩
    · exact decide_eq_true ⟨pos,last⟩
  have atSite (i : Nat) (bound : i<n) (present : w.testBit i=true) :
      (column n i).testBit w=true := (column_get n i w bound inside).trans present
  have blocked := row_blocks n w a d _ row (atSite _ (by omega) p0) (atSite _ (by omega) p1)
    (atSite _ (by omega) p2) (atSite _ last p3)
  exact Bool.noConfusion (facts.2.symm.trans blocked)

theorem rank_real (n m k : Nat) (within : m<2^n) (hit : (rankPlane n k).testBit m=true) :
    ∃ s : Nat → Bool, Free s n ∧ count s 0 n=k ∧ ∀ i<n, s i=true → m.testBit i=true := by
  obtain ⟨u,inside,valid,subset⟩ := origin n (validMasks n k) n m (by omega) within hit
  have physical := valid_sound n k u inside valid
  exact ⟨u.testBit,physical.1,physical.2,subset⟩

private theorem zero_count (a n : Nat) : count (fun _=>false) a n=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [count,ih]

theorem attained (n m limit : Nat) (within : m<2^n) (small : limit<16) :
    ∃ s : Nat → Bool, Free s n ∧ count s 0 n = read (build n limit) m ∧
      ∀ i<n, s i=true → m.testBit i=true := by
  induction limit with
  | zero =>
    refine ⟨fun _=>false,?_,?_,?_⟩
    · intro _ _ _ _ no
      cases no
    · simp [build,zero,read,zero_count]
    · intro _ _ no
      cases no
  | succ k ih =>
    rw [build,write_at _ _ _ _ small]
    cases yes : (rankPlane n (k+1)).testBit m
    · exact ih (by omega)
    · exact rank_real n m (k+1) within yes

theorem cap23_attained (m : Nat) (within : m<2^23) :
    ∃ s : Nat → Bool, Free s 23 ∧ count s 0 23=cap23 m ∧
      ∀ i<23, s i=true → m.testBit i=true := by
  have q : m/1024 < 2^13 := by
    change m/1024 < 8192
    change m < 8388608 at within
    omega
  have row := pages_at 13 (build 23 14) (m/1024) (m%1024) q (Nat.mod_lt _ (by decide))
  have total : 1024*(m/1024)+m%1024=m := Nat.div_add_mod _ _
  change ∃ s : Nat → Bool, Free s 23 ∧ count s 0 23=read (slot (pages 13 (build 23 14)) (m/1024)) (m%1024) ∧ _
  rw [row,total]
  exact attained 23 m 14 within (by decide)

#print axioms cap23_attained
end Erdos142Interval90.PhysicalExactness
