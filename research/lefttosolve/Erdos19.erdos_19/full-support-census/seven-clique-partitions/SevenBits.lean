import SevenGeometry
import SevenOrbitTable

namespace E19Seven

def rawColumn (rows : List Nat) (p : Nat) :=
  ((List.range rows.length).filter (fun i=>rows[i]!.testBit p)).foldl (fun a i=>a+2^i) 0

def fromBits (b : List Bool) :=
  ((List.range b.length).filter (fun i=>b[i]!)).foldl (fun a i=>a+2^i) 0

theorem rawColumn_bits (rows : List Nat) (p : Nat) :
    rawColumn rows p=fromBits (rows.map (fun m=>m.testBit p)) := by
  unfold rawColumn fromBits
  rw [List.length_map]
  congr 1
  apply List.filter_congr
  intro i h
  have lt:=List.mem_range.mp h
  have lt' : i<(rows.map (fun m=>m.testBit p)).length := by simpa using lt
  rw [getElem!_pos _ i lt,getElem!_pos _ i lt',List.getElem_map]

private theorem sevenList {α : Type} (xs : List α) (n : xs.length=7) :
    ∃ a b c d e f g,xs=[a,b,c,d,e,f,g] := by
  cases xs with
  | nil => simp at n
  | cons a xs =>
    cases xs with
    | nil => simp at n
    | cons b xs =>
      cases xs with
      | nil => simp at n
      | cons c xs =>
        cases xs with
        | nil => simp at n
        | cons d xs =>
          cases xs with
          | nil => simp at n
          | cons e xs =>
            cases xs with
            | nil => simp at n
            | cons f xs =>
              cases xs with
              | nil => simp at n
              | cons g xs =>
                cases xs with
                | nil => exact ⟨a,b,c,d,e,f,g,rfl⟩
                | cons x xs => simp at n

private theorem seven_bool_lookup : ∀ a b c d e f g : Bool, ∀ i : Fin 7,
    (fromBits [a,b,c,d,e,f,g]).testBit i.val=([a,b,c,d,e,f,g][i.val]!) := by decide +kernel

theorem seven_raw_bit (rows : List Nat) (n : rows.length=7) (p : Nat) (i : Fin 7) :
    (rawColumn rows p).testBit i.val = rows[i.val]!.testBit p := by
  rw [rawColumn_bits]
  have list := sevenList (rows.map (fun m=>m.testBit p)) (by simpa using n)
  obtain ⟨a,b,c,d,e,f,g,eq⟩:=list
  have eqbit := seven_bool_lookup a b c d e f g i
  rw [←eq] at eqbit
  have small : i.val<rows.length := by omega
  have small' : i.val<(rows.map (fun m=>m.testBit p)).length := by simpa using small
  simpa only [getElem!_pos (rows.map (fun m=>m.testBit p)) i.val small',getElem!_pos rows i.val small,List.getElem_map] using eqbit

private theorem lastBit : ∀ m : Fin 64, ∀ on : Bool, ∀ i : Fin 7,
    (if on then 64+m.val else m.val).testBit i.val =
    if i.val<6 then m.val.testBit i.val else on := by decide +kernel

theorem seven_actual_bit (inc : Nat → Nat → Bool) (on : Nat → Bool) (p : Nat) (i : Fin 7) :
    (if on p then 64+signature inc p else signature inc p).testBit i.val =
      if i.val<6 then inc i.val p else on p := by
  have b := lastBit ⟨_,signature_range inc p⟩ (on p) i
  by_cases h : i.val<6
  · simpa only [if_pos h,signature_bit inc p i.val h] using b
  · simpa only [if_neg h] using b

theorem raw_forms (rows cols : List Nat) (e : columnsOf rows=cols) :
    cols.Perm ((List.range 13).map (rawColumn rows)) := by
  rw [←e]
  exact List.mergeSort_perm _ _
end E19Seven
#print axioms E19Seven.seven_raw_bit
#print axioms E19Seven.seven_actual_bit
