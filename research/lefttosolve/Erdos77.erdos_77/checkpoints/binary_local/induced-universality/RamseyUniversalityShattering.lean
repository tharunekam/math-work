prelude
import RamseyUniversalityProfiles

namespace Erdos77Universality

/-- Read the i-th entry in a binary column of length a. -/
def column : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | _+1,m,0 => decide (m%2=1)
  | a+1,m,i+1 => column a (m/2) i

theorem all_columns (a : Nat) (pattern : Fin a → Bool) :
    ∃ j : Fin (2^a), ∀ i, column a j.val i.val=pattern i := by
  induction a with
  | zero => exact ⟨0,fun i => i.elim0⟩
  | succ a ih =>
    obtain ⟨j,hj⟩ := ih (fun i => pattern i.succ)
    cases hp : pattern 0 with
    | false =>
      refine ⟨⟨2*j.val,by rw [Nat.pow_succ]; omega⟩,?_⟩
      intro i
      induction i using Fin.cases with
      | zero => simp [column,hp]
      | succ i =>
        change column a (2*j.val/2) i.val=pattern i.succ
        simpa only [show 2*j.val/2=j.val by omega] using hj i
    | true =>
      refine ⟨⟨2*j.val+1,by rw [Nat.pow_succ]; omega⟩,?_⟩
      intro i
      induction i using Fin.cases with
      | zero => simp [column,hp]
      | succ i =>
        change column a ((2*j.val+1)/2) i.val=pattern i.succ
        simpa only [show (2*j.val+1)/2=j.val by omega] using hj i

/-- A single prescribed five-vertex base graph is shattered by its external
neighborhoods. All thirty-two distinct patterns occur around the same core,
and the corresponding outside vertices can be required to induce any chosen
ordered 32-vertex graph at the same time. -/
theorem shattered_five {V : Type} (R : V → V → Bool)
    (A : Fin 5 → Fin 5 → Bool) (B : Fin 32 → Fin 32 → Bool) (k : Nat) (hk : 65536≤k)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (order : 2^((k-2)/2)≤S.length) :
    ∃ u : Fin 5 → V, ∃ v : Fin 32 → V, (∀ i,u i∈S) ∧ (∀ j,v j∈S) ∧
      (∀ i j, i≠j → u i≠u j) ∧ (∀ i j, i≠j → v i≠v j) ∧ (∀ i j, u i≠v j) ∧
      (∀ i j, i.val<j.val → R (u i) (u j)=A i j) ∧
      (∀ pattern : Fin 5 → Bool, ∃ j, ∀ i, R (u i) (v j)=pattern i) ∧
      (∀ i j, i.val<j.val → R (v i) (v j)=B i j) := by
  let P (i : Fin 5) (j : Fin 32) := column 5 j.val i.val
  let H := profileTemplate A P B
  obtain ⟨e,mem,within,_,edges⟩ := pack_growing R k 37 1 (by omega) (by decide) (by omega)
    (fun _ => H) S uniq cap (thirty_seven_scale k hk) order (by simp)
  have copy : Induced R H S := ⟨e 0,within 0,mem 0,edges 0⟩
  obtain ⟨u,v,um,vm,ui,vi,dis,old,cross,out⟩ := profiles_of_induced R A P B S copy
  refine ⟨u,v,um,vm,ui,vi,dis,old,?_,out⟩
  intro pattern
  obtain ⟨j,hj⟩ := all_columns 5 pattern
  exact ⟨j,fun i => (cross i j).trans (hj i)⟩

end Erdos77Universality
#print axioms Erdos77Universality.all_columns
#print axioms Erdos77Universality.shattered_five
