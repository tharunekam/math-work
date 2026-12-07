import NineCutExhaustive

namespace Erdos132.NineCut

abbrev E (q : Nat) (a b : Fin 9) : Prop := adjacent q a.val b.val = true

/-- Three properties supplied by a diameter graph when every five sites
realize its diameter and its nonisolated sites have degree two. -/
structure Admissible (q : Nat) : Prop where
  degree : ∀ x a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
    E q x a → E q x b → E q x c → False
  dense : ∀ f : Fin 5 → Fin 9, (∀ i j, f i=f j → i=j) →
    (∀ i j, i≠j → adjacent q (f i).val (f j).val=false) → False
  cut : ∀ a b : Fin 9, E q a b → ∃ f : Fin 9 → Bool,
    ∀ x y : Fin 9, x≠a → x≠b → y≠a → y≠b → E q x y → f x≠f y

private theorem flip_of_ne {a b : Bool} (h : a≠b) : b=(!a) := by
  cases a <;> cases b <;> simp_all

private theorem odd_boolean_cycle (k : Nat) (odd : k%2=1) (g : Nat → Bool)
    (alt : ∀ i, i<k → g i≠g ((i+1)%k)) : False := by
  have cycle (i : Nat) (hi : i≤k) : g (i%k) = if i%2=0 then g 0 else !(g 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have small : i<k := by omega
      have h := flip_of_ne (alt i small)
      have before := ih (by omega)
      rw [Nat.mod_eq_of_lt small] at before
      by_cases parity : i%2=0
      · rw [if_pos parity] at before
        rw [if_neg (by omega : ¬(i+1)%2=0)]
        simpa only [before] using h
      · rw [if_neg parity] at before
        rw [if_pos (by omega : (i+1)%2=0)]
        simpa only [before,Bool.not_not] using h
  have last := cycle k (Nat.le_refl k)
  rw [Nat.mod_self,if_neg (by omega : ¬k%2=0)] at last
  cases z : g 0 <;> simp [z] at last

private theorem distinct_vertex {w : Nat}
    (injective : ∀ i j : Fin 9, vertex w i.val=vertex w j.val → i=j)
    {i j : Nat} (hi : i<9) (hj : j<9) (different : i≠j) : vertex w i≠vertex w j :=
  fun eq => different (congrArg Fin.val (injective ⟨i,hi⟩ ⟨j,hj⟩ eq))

private theorem odd_impossible (q w k : Nat) (A : Admissible q) (bound : k≤7)
    (odd : k%2=1) (injective : ∀ i j : Fin 9, vertex w i.val=vertex w j.val → i=j)
    (first : edgesOf q w 0 1=true) (rest : circuit q w 2 k=true) : False := by
  obtain ⟨f,hf⟩ := A.cut _ _ first
  have steps : ∀ j : Fin k, edgesOf q w (2+j.val) (2+(j.val+1)%k)=true := of_decide_eq_true rest
  apply odd_boolean_cycle k odd (fun t => f (vertex w (2+t)))
  intro i hi
  have next : (i+1)%k<k := Nat.mod_lt _ (by omega)
  apply hf
  · exact distinct_vertex injective (by omega) (by decide) (by omega)
  · exact distinct_vertex injective (by omega) (by decide) (by omega)
  · exact distinct_vertex injective (by omega) (by decide) (by omega)
  · exact distinct_vertex injective (by omega) (by decide) (by omega)
  · exact steps ⟨i,hi⟩

/-- On all 8,192 normalized cut graphs, degree, independence and strict
separation leave only a Hamiltonian cycle, supplied with a vertex order. -/
theorem hamiltonian (q : Fin 8192) (A : Admissible q.val) :
    ∃ p : Fin 9 → Fin 9, (∀ i j, p i=p j → i=j) ∧
      ∀ j : Fin 9, E q.val (p j) (p ⟨(j.val+1)%9,Nat.mod_lt _ (by decide)⟩) := by
  let w := witness q.val
  have witnessOK : fits q.val w=true := exhaustive q
  have inj : ∀ i j : Fin 9, vertex w i.val=vertex w j.val → i=j := chart_injective q.val
  by_cases e0 : kind w=0
  · have h : (edgesOf q.val w 0 1=true ∧ edgesOf q.val w 0 2=true) ∧ edgesOf q.val w 0 3=true := by
      simpa [fits,e0,and_assoc] using witnessOK
    exact False.elim (A.degree _ _ _ _ (distinct_vertex inj (by decide) (by decide) (by decide))
      (distinct_vertex inj (by decide) (by decide) (by decide))
      (distinct_vertex inj (by decide) (by decide) (by decide)) h.1.1 h.1.2 h.2)
  by_cases e1 : kind w=1
  · have h : independent q.val w=true := by simpa [fits,e0,e1] using witnessOK
    apply False.elim
    apply A.dense (fun i => vertex w i.val)
    · intro i j eq
      apply Fin.ext
      exact congrArg Fin.val (inj ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ eq)
    · exact of_decide_eq_true h
  by_cases e2 : kind w=2
  · have h : edgesOf q.val w 0 1=true ∧ circuit q.val w 2 3=true := by
      simpa [fits,e0,e1,e2] using witnessOK
    exact False.elim (odd_impossible _ _ 3 A (by decide) (by decide) inj h.1 h.2)
  by_cases e3 : kind w=3
  · have h : edgesOf q.val w 0 1=true ∧ circuit q.val w 2 5=true := by
      simpa [fits,e0,e1,e2,e3] using witnessOK
    exact False.elim (odd_impossible _ _ 5 A (by decide) (by decide) inj h.1 h.2)
  by_cases e4 : kind w=4
  · have h : edgesOf q.val w 0 1=true ∧ circuit q.val w 2 7=true := by
      simpa [fits,e0,e1,e2,e3,e4] using witnessOK
    exact False.elim (odd_impossible _ _ 7 A (by decide) (by decide) inj h.1 h.2)
  by_cases e5 : kind w=5
  · have h : circuit q.val w 0 9=true := by simpa [fits,e0,e1,e2,e3,e4,e5] using witnessOK
    have c : ∀ j : Fin 9, edgesOf q.val w (0+j.val) (0+(j.val+1)%9)=true := of_decide_eq_true h
    refine ⟨fun i => vertex w i.val,inj,?_⟩
    intro j
    simpa only [Nat.zero_add] using c j
  · simp [fits,e0,e1,e2,e3,e4,e5] at witnessOK

end Erdos132.NineCut
#print axioms Erdos132.NineCut.hamiltonian
