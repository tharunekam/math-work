import FirstZeroRaw
import Mathlib.Tactic

/-! Interpret the 139 physical variables and every prefix-count gate as actual colors and cardinalities. -/
namespace Green17FirstZero

def population (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => population g i + (if g i then 1 else 0)

def read (g : Nat → Bool) (v : Nat) : Bool :=
  if v<139 then g v else if v=1949 then true else if v=1950 then false
  else decide ((v-139)%13+1≤population g ((v-139)/13+1))

def meets (g : Nat → Bool) (c : Clause) : Prop :=
  c.any (fun l => read g (address l.1)==l.2)=true

theorem read_cell (g : Nat → Bool) {i : Nat} (h : i<139) :
    read g (address (.cell i))=g i := by simp [read,address,h]

theorem read_count (g : Nat → Bool) {i k : Nat} (hi : i≤139) (hk : k≤13) :
    read g (address (.count i k))=decide (k≤population g i) := by
  by_cases k0 : k=0
  · subst k; simp [address,read]
  by_cases i0 : i=0
  · subst i; simp [address,read,k0,population]
  let n := 139+(i-1)*13+(k-1)
  have lo : ¬n<139 := by dsimp [n];omega
  have hi' : n<1949 := by dsimp [n];omega
  have key : (n-139)%13+1=k := by dsimp [n];omega
  have pos : (n-139)/13+1=i := by dsimp [n];omega
  change read g (if k=0 then 1949 else if i=0 then 1950 else n)=_
  simp [k0,i0,read,lo,show n≠1949 by omega,show n≠1950 by omega,key,pos]

def Free (g : Nat → Bool) (m : Nat) (color : Bool) : Prop :=
  ∀ a d : Nat, 0<d → a+m*d<139 → ¬∀ j : Fin (m+1), g (a+j.val*d)=color

theorem geometry_meets {g : Nat → Bool} {m : Nat} {pol : Bool}
    (free : Free g m (!pol)) {c : Clause} (hc : c∈geometry m pol) : meets g c := by
  obtain ⟨q,_,row⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp row
  have lim:=List.mem_range.mp am
  obtain ⟨j,jh⟩ := Classical.not_forall.mp (free a (q+1) (by omega) (by omega))
  have hit : g (a+j.val*(q+1))=pol := by cases pol <;> cases e : g (a+j.val*(q+1)) <;> simp_all
  have bound : j.val*(q+1)≤m*(q+1) := Nat.mul_le_mul_right _ (by have := j.isLt;omega)
  exact List.any_eq_true.mpr ⟨(.cell (a+j.val*(q+1)),pol),List.mem_map.mpr
    ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩,by simp [read_cell g (by omega : a+j.val*(q+1)<139),hit]⟩

private theorem rules (a b z x : Bool) (eq : z=(a || (x && b))) :
    ((!a)||z)=true ∧ ((!x)||(!b)||z)=true ∧ ((!z)||a||x)=true ∧ ((!z)||a||b)=true := by
  cases a <;> cases b <;> cases z <;> cases x <;> simp_all

theorem transition_meets (g : Nat → Bool) {i k : Nat}
    (ip : 0< i) (ib : i≤139) (kp : 0<k) (kb : k≤13) {c : Clause}
    (member : c∈transition i k) : meets g c := by
  let a := read g (address (.count (i-1) k))
  let b := read g (address (.count (i-1) (k-1)))
  let z := read g (address (.count i k))
  let x := read g (address (.cell (i-1)))
  have step : population g i=population g (i-1)+(if g (i-1) then 1 else 0) := by
    cases i with
    | zero => omega
    | succ t => rfl
  have gate : z=(a || (x && b)) := by
    dsimp [z,a,x,b]
    rw [read_count g ib kb,read_count g (by omega) kb,read_cell g (by omega),read_count g (by omega) (by omega)]
    by_cases h1 : k≤population g (i-1) <;> by_cases h2 : k-1≤population g (i-1) <;>
      cases hx : g (i-1) <;> simp [step,h1,h2,hx] <;> omega
  have q:=rules a b z x gate
  simp only [transition,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · simpa [meets,pos,neg,a,b,z,x] using q.1
  · simpa [meets,pos,neg,a,b,z,x,Bool.or_assoc] using q.2.1
  · simpa [meets,pos,neg,a,b,z,x,Bool.or_assoc] using q.2.2.1
  · simpa [meets,pos,neg,a,b,z,x,Bool.or_assoc] using q.2.2.2

theorem all_transitions (g : Nat → Bool) {c : Clause} (member : c∈transitions) : meets g c := by
  obtain ⟨i,im,cls⟩:=List.mem_flatMap.mp member
  obtain ⟨k,km,row⟩:=List.mem_flatMap.mp cls
  have il:=List.mem_range.mp im
  have kl:=List.mem_range.mp km
  exact transition_meets g (by omega) (by omega) (by omega) (by omega) row

theorem realize (g : Nat → Bool) (second : Nat) (w : Bool)
    (all : ∀ c∈symbolic second w, meets g c) : (source second w).eval (read g)=true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hm
  change c ∈ (((symbolic second w).map encode).filter keep).toArray at hm
  have h : c ∈ ((symbolic second w).map encode).filter keep := by simpa using hm
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  simpa [Std.Sat.CNF.Clause.eval,encode,meets,List.any_map,Function.comp_def] using all row member

theorem adjacent_lower {g : Nat → Bool} (numeric : (source 1 false).Unsat)
    (red : Free g 2 true) (blue : Free g 16 false)
    (left : g 0=true) (next : g 1=true) (last : g 138=false) : 13≤population g 139 := by
  by_contra bad
  have lo : ¬13≤population g 139 := bad
  have zero : read g (address .bot)=false := rfl
  have one : read g (address .top)=true := rfl
  have ctx : ∀c∈context 1, meets g c := by
    intro c member
    simp [context] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [meets,pos,neg,zero,one,read_cell,read_count,lo,left,next,last]
  have ok := realize g 1 false (by
    intro c member
    simp [symbolic] at member
    rcases member with h|h|h|h
    · exact geometry_meets (by simpa using red) h
    · exact geometry_meets (by simpa using blue) h
    · exact all_transitions g h
    · exact ctx _ h)
  exact Bool.noConfusion ((numeric _).symm.trans ok)

#print axioms adjacent_lower
end Green17FirstZero
