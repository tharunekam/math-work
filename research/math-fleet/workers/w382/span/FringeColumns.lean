import CatalogueCNF

namespace Erdos142Interval90.FringeColumns
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

abbrev Row := Nat × List Nat

def columnAt (w left full : Nat) (col : Nat → Nat) (x : Nat) : Nat :=
  if x < w then if left.testBit x then full else 0
  else if 45 ≤ x ∧ x < 45+w then col (x-45) else 0

private theorem selected_at {w left full t : Nat} {col : Nat → Nat} {s : Nat → Bool}
    (first : Contains s w left) (last : ∀ i < w, (col i).testBit t = true → s (45+i) = true)
    {x : Nat} (hit : (columnAt w left full col x).testBit t = true) : s x = true := by
  by_cases h : x < w
  · cases z : left.testBit x with
    | true => exact first x h z
    | false => simp [columnAt,h,z] at hit
  · by_cases k : 45 ≤ x ∧ x < 45+w
    · simp only [columnAt,if_neg h,if_pos k] at hit
      have point := last (x-45) (by omega) hit
      simpa only [show 45+(x-45) = x by omega] using point
    · simp [columnAt,h,k] at hit

def obstructed (w left full : Nat) (col : Nat → Nat) (code : Nat) : Nat :=
  let a := code%128
  let d := code/128
  let cell := columnAt w left full col
  if 0 < d ∧ a+3*d < 45+w then
    cell a &&& cell (a+d) &&& cell (a+2*d) &&& cell (a+3*d)
  else 0

theorem clear {w left full t : Nat} {col : Nat → Nat} {s : Nat → Bool}
    (free : Free s (45+w)) (first : Contains s w left)
    (last : ∀ i < w, (col i).testBit t = true → s (45+i) = true) (code : Nat) :
    (obstructed w left full col code).testBit t = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  by_cases h : 0 < code/128 ∧ code%128+3*(code/128) < 45+w
  · simp only [obstructed,if_pos h,Nat.testBit_and,Bool.and_eq_true_iff] at hit
    obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := hit
    exact free _ _ h.1 h.2 (selected_at first last a) (selected_at first last b)
      (selected_at first last c) (selected_at first last e)
  · simp only [obstructed,if_neg h] at hit <;> simp at hit

def unions (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | h::t => f h ||| unions f t

theorem origin_of_union {f : Nat → Nat} {t : Nat} {xs : List Nat}
    (one : (unions f xs).testBit t = true) : ∃ k ∈ xs, (f k).testBit t = true := by
  induction xs with
  | nil => simp [unions] at one
  | cons x xs ih =>
    rw [unions, Nat.testBit_or, Bool.or_eq_true_iff] at one
    rcases one with h | h
    · exact ⟨x,List.mem_cons_self,h⟩
    · obtain ⟨k,hk,yes⟩ := ih h
      exact ⟨k,List.mem_cons_of_mem _ hk,yes⟩

def intersection (full : Nat) (col : Nat → Nat) : List Nat → Nat
  | [] => full
  | h::t => col h &&& intersection full col t

private theorem intersection_site {full t k : Nat} {col : Nat → Nat} {xs : List Nat}
    (sites : (intersection full col xs).testBit t = true) (mem : k ∈ xs) :
    (col k).testBit t = true := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [intersection,Nat.testBit_and,Bool.and_eq_true_iff] at sites
    rcases List.mem_cons.mp mem with rfl | later
    · exact sites.1
    · exact ih sites.2 later

def leftColumns (w full : Nat) (col : Nat → Nat) (m : Nat) :=
  intersection full col ((List.range w).filter m.testBit)

def checked (w n : Nat) (col : Nat → Nat) (r : Row) : Bool :=
  unions (obstructed w r.1 (2^n-1) col) r.2 == 2^n-1

theorem incompatible {w n u v : Nat} {col : Nat → Nat} {table : List Row} {s : Nat → Bool}
    (free : Free s (45+w)) (leftIndex : u < n) (rightIndex : v < n)
    (left : ∀ j < w, (col j).testBit u = true → s j = true)
    (right : ∀ j < w, (col j).testBit v = true → s (45+j) = true)
    (leftCover : unions (leftColumns w (2^n-1) col) (table.map Prod.fst) = 2^n-1)
    (rightCover : table.all (checked w n col) = true) : False := by
  have bit : (unions (leftColumns w (2^n-1) col) (table.map Prod.fst)).testBit u = true := by
    rw [leftCover,Nat.testBit_two_pow_sub_one]
    simp [leftIndex]
  obtain ⟨anchor,member,allSites⟩ := origin_of_union bit
  obtain ⟨row,inTable,eq⟩ := List.mem_map.mp member
  subst anchor
  have inc : Contains s w row.1 := by
    intro j hj on
    apply left j hj
    exact intersection_site allSites (List.mem_filter.mpr ⟨List.mem_range.mpr hj,on⟩)
  have blocked : unions (obstructed w row.1 (2^n-1) col) row.2 = 2^n-1 :=
    beq_iff_eq.mp (List.all_eq_true.mp rightCover row inTable)
  have live : (unions (obstructed w row.1 (2^n-1) col) row.2).testBit v = true := by
    rw [blocked,Nat.testBit_two_pow_sub_one]
    simp [rightIndex]
  obtain ⟨k,_,hk⟩ := origin_of_union live
  have absent := clear (full:=2^n-1) free inc right k
  simp [hk] at absent

def recovered (w : Nat) (col : Nat → Nat) (t : Nat) := mask (fun i => (col i).testBit t) 0 w

theorem membership {w t : Nat} {col : Nat → Nat} {s : Nat → Bool}
    (h : Contains s w (recovered w col t)) : ∀ i < w, (col i).testBit t = true → s i = true := by
  intro i hi on
  apply h i hi
  simpa only [recovered,mask_testBit _ _ _ _ hi,Nat.zero_add] using on

theorem table_excludes {w n : Nat} {col : Nat → Nat} {table : List Row} {words : List Nat}
    (enumerated : words = (List.range n).map (recovered w col))
    (leftCover : unions (leftColumns w (2^n-1) col) (table.map Prod.fst) = 2^n-1)
    (rightCover : table.all (checked w n col) = true)
    {s : Nat → Bool} (free : Free s (45+w))
    (first : ∃ m ∈ words, Contains s w m)
    (last : ∃ m ∈ words, Contains (fun i => s (45+i)) w m) : False := by
  rw [enumerated] at first last
  obtain ⟨l,hl,selectedL⟩ := first
  obtain ⟨r,hr,selectedR⟩ := last
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp hl
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp hr
  rw [←eu] at selectedL
  rw [←ev] at selectedR
  exact incompatible free (List.mem_range.mp hu) (List.mem_range.mp hv)
    (membership selectedL) (membership selectedR) leftCover rightCover

#print axioms table_excludes
#print axioms incompatible
#print axioms membership
end Erdos142Interval90.FringeColumns
