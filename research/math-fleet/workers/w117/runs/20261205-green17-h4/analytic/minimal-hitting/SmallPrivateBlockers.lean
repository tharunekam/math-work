import Private17

/-! In a minimal hitting coloring, another red point on every progression through x precludes a red x. -/
namespace Green17Private

def coveredThrough (x : Nat) (blocking : List Nat) (d j : Nat) : Bool :=
  let a := x-j*d
  if j*d≤x ∧ a+16*d<278 then
    (List.range 17).any (fun k => decide (a+k*d≠x ∧ a+k*d∈blocking))
  else true

def blocksPrivate (x : Nat) (blocking : List Nat) : Bool :=
  (List.range 17).all fun t => (List.range 17).all fun j => coveredThrough x blocking (t+1) j

theorem blocked_private_impossible {r : Nat → Bool} {x : Nat} {blocking : List Nat}
    (checked : blocksPrivate x blocking=true) (uniqueRow : PrivateRow r x)
    (red : ∀ y∈blocking, r y=true) : False := by
  obtain ⟨a,d,pos,room,⟨j,lim,atX⟩,uniqueRed⟩ := uniqueRow
  have dsmall : d-1<17 := by omega
  have dback : d-1+1=d := by omega
  have start : x-j*d=a := by omega
  have allowed : j*d≤x ∧ a+16*d<278 := ⟨by omega,room⟩
  have scan := List.all_eq_true.mp checked (d-1) (List.mem_range.mpr dsmall)
  have atRow := List.all_eq_true.mp scan j (List.mem_range.mpr lim)
  change coveredThrough x blocking (d-1+1) j=true at atRow
  rw [dback] at atRow
  simp only [coveredThrough,start,if_pos allowed] at atRow
  obtain ⟨k,mem,yes⟩ := List.any_eq_true.mp atRow
  have condition : a+k*d≠x ∧ a+k*d∈blocking := of_decide_eq_true yes
  exact condition.1 (uniqueRed k (List.mem_range.mp mem) (red _ condition.2))

theorem blocks_page (page : List (Nat × List Nat))
    (allChecked : page.all (fun c => blocksPrivate c.1 c.2)=true) :
    ∀ c∈page, ∀ r : Nat → Bool, PrivateRow r c.1 → (∀ y∈c.2, r y=true) → False := by
  intro c member r witness allRed
  exact blocked_private_impossible (List.all_eq_true.mp allChecked c member) witness allRed

#print axioms blocked_private_impossible
#print axioms blocks_page
end Green17Private
