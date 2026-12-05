import CycleTubeWitnesses
import Init

namespace VegaCycleTubes
noncomputable section

theorem both_true (a b : Bool) : both a b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

theorem valid_data {m : Nat} {x : Span} (h : valid m x=true) :
    x.lo<x.hi ∧ x.hi≤4 ∧ fits m x.lo (half m x.lo x)=true ∧
    fits m x.hi (half m x.hi x)=true ∧
    VegaCycleTubes.matches x.target x.lo x.lo (sparseMixed (half m x.lo x) (half m x.lo x))=true ∧
    VegaCycleTubes.matches x.target x.lo x.hi (sparseMixed (half m x.lo x) (half m x.hi x))=true ∧
    VegaCycleTubes.matches x.target x.hi x.hi (sparseMixed (half m x.hi x) (half m x.hi x))=true := by
  simp only [valid,both_true,Nat.ble_eq] at h
  obtain ⟨lo,hi,_,_,_,fl,fr,ll,lr,_,rr⟩ := h
  exact ⟨lo,hi,fl,fr,ll,lr,rr⟩

variable {R : Type} [LE R] [DecidableRel (fun a b : R => a ≤ b)]

def selectedTarget (clock : Nat → R) (t : R) : List Span → Nat
  | [] => 0
  | x :: xs => if t≤clock x.hi then x.target else selectedTarget clock t xs

theorem find_span (clock : Nat → R) (reverse : ∀ a b : R, ¬a≤b → b≤a)
    (m : Nat) (spans : List Span) (a : Nat) (t : R)
    (pass : chain m a spans=true) (ha : a<4)
    (lower : clock a≤t) (upper : t≤clock 4) :
    ∃ x∈spans, valid m x=true ∧ clock x.lo≤t ∧ t≤clock x.hi ∧
      selectedTarget clock t spans=x.target := by
  induction spans generalizing a with
  | nil =>
    have eq : a=4 := Nat.eq_of_beq_eq_true pass
    omega
  | cons x xs ih =>
    obtain ⟨hm,rest⟩ := (both_true _ _).mp pass
    have eq : x.lo=a := Nat.eq_of_beq_eq_true hm
    obtain ⟨hv,htail⟩ := (both_true _ _).mp rest
    by_cases h : t≤clock x.hi
    · exact ⟨x,List.mem_cons_self,hv,eq.symm ▸ lower,h,by simp [selectedTarget,h]⟩
    · have ne : x.hi≠4 := by
        intro eq4
        exact h (by simpa only [eq4] using upper)
      have hi := (valid_data hv).2.1
      obtain ⟨y,hy,vy,yl,yr,yt⟩ := ih x.hi htail (by omega) (reverse _ _ h)
      exact ⟨y,List.mem_cons_of_mem _ hy,vy,yl,yr,by simpa only [selectedTarget,if_neg h] using yt⟩

private theorem schedule_pass (p : Nat × List Span) (xs : List (Nat × List Span))
    (h : allSchedules xs=true) (hp : p∈xs) : chain p.1 0 p.2=true := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := (both_true _ _).mp h
    rcases List.mem_cons.mp hp with eq | hm
    · simpa only [eq] using ha
    · exact ih ht hm

def schedule (k : Fin 66) : Nat × List Span :=
  schedules[k.val]'(by simpa only [support_count] using k.isLt)

theorem every_parameter_has_span (clock : Nat → R) (reverse : ∀ a b : R, ¬a≤b → b≤a)
    (k : Fin 66) (t : R) (h0 : clock 0≤t) (h1 : t≤clock 4) :
    ∃ x∈(schedule k).2, valid (schedule k).1 x=true ∧ clock x.lo≤t ∧ t≤clock x.hi ∧
      selectedTarget clock t (schedule k).2=x.target := by
  have mem : schedule k∈schedules := by
    unfold schedule
    exact List.getElem_mem (by simpa only [support_count] using k.isLt)
  exact find_span clock reverse _ _ 0 t (schedule_pass _ _ all_witnesses mem)
    (by decide) h0 h1

end
end VegaCycleTubes
#print axioms VegaCycleTubes.valid_data
#print axioms VegaCycleTubes.every_parameter_has_span
