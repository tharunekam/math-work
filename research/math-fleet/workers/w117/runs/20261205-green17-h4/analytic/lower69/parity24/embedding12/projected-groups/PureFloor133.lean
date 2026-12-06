import Floor133Raw
import AdjacentThreshold

namespace Green17FirstZero.Floor133

theorem eleven (closed : source.Unsat) (g : Nat → Bool)
    (red : FreeAt 133 g 2 true) (blue : FreeAt 133 g 16 false) :
    11≤population g 133 := by
  by_contra no
  have ctx : ∀c∈([[pos .top],[neg .bot],[neg (.count 133 11)]] : List Clause),meets g c := by
    intro c hc
    have bot : read g (address .bot)=false := rfl
    have top : read g (address .top)=true := rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> simp [meets,pos,neg,read_count,bot,top,no]
  have all : ∀c∈formula,meets g c := by
    intro c hc
    simp only [formula,List.mem_append] at hc
    rcases hc with hr|hb|ht|he
    · exact geometricAt_meets (by decide) (by simpa using red) hr
    · exact geometricAt_meets (by decide) (by simpa using blue) hb
    · obtain ⟨i,im,h⟩:=List.mem_flatMap.mp ht
      obtain ⟨k,km,mem⟩:=List.mem_flatMap.mp h
      have ib:=List.mem_range.mp im
      have kb:=List.mem_range.mp km
      exact transition_meets g (by omega) (by omega) (by omega) (by omega) mem
    · exact ctx c he
  have valid : source.eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hc
    change c∈((formula.map encode).filter keep).toArray at hc
    have h : c∈(formula.map encode).filter keep := by simpa using hc
    obtain ⟨row,mem,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
    simpa [Std.Sat.CNF.Clause.eval,encode,meets,List.any_map,Function.comp_def] using all row mem
  exact Bool.noConfusion ((closed _).symm.trans valid)

def thin (i : Nat) : Bool :=
  ([13,30,43,50,64,77,81,94,103,116] : List Nat).contains i

set_option maxHeartbeats 0 in
theorem sharp_witness : FreeAt 132 thin 2 true ∧ FreeAt 132 thin 16 false ∧ population thin 132=10 :=
  ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel),by decide⟩

def ForcesEleven (n : Nat) := ∀g : Nat → Bool,FreeAt n g 2 true → FreeAt n g 16 false → 11≤population g n

theorem exact_threshold (closed : source.Unsat) (n : Nat) : ForcesEleven n ↔ 133≤n := by
  constructor
  · intro force
    by_contra fail
    have fit : n≤132 := by omega
    have m:=sharp_witness
    have lo:=force thin (restrict_free fit m.1) (restrict_free fit m.2.1)
    have hi:=monotone_population thin fit
    rw [m.2.2] at hi
    omega
  · intro fit f hr hb
    exact Nat.le_trans (eleven closed f (restrict_free fit hr) (restrict_free fit hb)) (monotone_population f fit)

private theorem shift_free {n w s m : Nat} {color : Bool} {g : Nat → Bool}
    (fit : s+w≤n) (h : FreeAt n g m color) : FreeAt w (fun i=>g (s+i)) m color := by
  intro a d dp room allRed
  apply h (s+a) d dp (by omega)
  intro j
  simpa only [Nat.add_assoc] using allRed j

private theorem count_sum (g : Nat → Bool) (s w : Nat) :
    population g (s+w)=population g s+population (fun i=>g (s+i)) w := by
  induction w with
  | zero => simp [population]
  | succ w ih => simp only [Nat.add_succ,population,ih,Nat.add_assoc]

theorem thirteen_if_separated (closed : source.Unsat) (n : Nat) (g : Nat → Bool)
    (red : FreeAt n g 2 true) (blue : FreeAt n g 16 false)
    (a b : Nat) (gap : a+134≤b) (room : b<n) (r0 : g a=true) (r1 : g b=true) :
    13≤population g n := by
  have fit : (a+1)+133≤n := by omega
  have central:=eleven closed (fun i=>g ((a+1)+i)) (shift_free fit red) (shift_free fit blue)
  have prior:=count_sum g (a+1) 133
  have atB:=monotone_population g (show a+1+133≤b by omega)
  have whole:=monotone_population g (show b+1≤n by omega)
  have before : population g (a+1)=population g a+1 := by simp [population,r0]
  have after : population g (b+1)=population g b+1 := by simp [population,r1]
  omega

#print axioms sharp_witness
#print axioms exact_threshold
#print axioms thirteen_if_separated
end Green17FirstZero.Floor133
