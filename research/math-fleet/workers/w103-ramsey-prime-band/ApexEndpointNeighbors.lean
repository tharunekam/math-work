import ApexAmbient

/-! Delete the absolute point (0,0) and the apex of its class from the affine
polarity graph with one apex per class. Each surviving vertex has p distinct
neighbors. This realizes the odd-prime t=2 case of Zhang, Chen and Cheng,
Discrete Mathematics 340 (2017). -/
namespace Ramsey552.ApexEndpointNeighbors
open PrimeFiber EdgePentagons

abbrev Full (p : Nat) := Sum (Vertex p p) (Fin p)

def Keep {p : Nat} : Full p → Prop
  | .inl u => u.1.val≠0 ∨ u.2.val≠0
  | .inr i => i.val≠0

private theorem not_dvd {p : Nat} (v : Fin p) (nz : v.val≠0) :
    ¬(p:Int) ∣ (v.val:Int) := by
  intro h
  have rem := Int.emod_eq_zero_of_dvd h
  rw [Int.emod_eq_of_lt (by omega) (by have := v.isLt;omega)] at rem
  omega

private theorem neighbor_kept {p : Nat} (pos : 0<p) (u : Vertex p p)
    (nz : u.2.val≠0) (j : Fin p) : Keep (.inl (neighbor pos u j)) := by
  by_cases j0 : j.val=0
  · right
    intro y0
    have h := neighbor_block pos u j
    change (p:Int) ∣ (u.2.val:Int)+(neighbor pos u j).2.val-(u.1.val:Int)*j.val at h
    exact not_dvd u.2 nz (by simpa [j0,y0] using h)
  · exact Or.inl j0

private theorem nonsquare_at_zero {p : Nat} (prime : PrimeRuler.PrimeDivisor p)
    (u : Vertex p p) (i0 : u.1.val≠0) (x0 : u.2.val=0) : ¬Block u u := by
  intro h
  have divides : (p:Int) ∣ (u.1.val:Int)*u.1.val := by simpa [Block,x0] using h
  exact (prime _ _ divides).elim (not_dvd u.1 i0) (not_dvd u.1 i0)

private theorem off_diagonal {p : Nat} (big : 2<p) (prime : PrimeRuler.PrimeDivisor p)
    (u : Vertex p p) (i0 : u.1.val=0) (x0 : u.2.val≠0) : ¬Block u u := by
  intro h
  have divides : (p:Int) ∣ 2*(u.2.val:Int) := by
    rw [show 2*(u.2.val:Int)=(u.2.val:Int)+u.2.val by omega]
    simpa [Block,i0] using h
  exact (prime _ _ divides).elim (not_dvd (⟨2,big⟩ : Fin p) (by change (2:Nat)≠0;decide))
    (not_dvd u.2 x0)

def HasNeighbors {p : Nat} (x : Full p) : Prop :=
  ∃ f : Fin p → Full p, (∀i j, f i=f j → i=j) ∧
    ∀j, Keep (f j) ∧ ApexAmbient.Adj id x (f j)

private theorem use_apex {p : Nat} (pos : 0<p) (u : Vertex p p) (i0 : u.1.val≠0)
    (skip : Fin p) (keep : ∀j, j≠skip → Keep (.inl (neighbor pos u j)))
    (away : ∀j, j≠skip → u≠neighbor pos u j) : HasNeighbors (.inl u) := by
  let f (j : Fin p) : Full p := if j=skip then .inr u.1 else .inl (neighbor pos u j)
  refine ⟨f,?_,?_⟩
  · intro i j e
    by_cases hi : i=skip <;> by_cases hj : j=skip
    · exact hi.trans hj.symm
    · simp [f,hi,hj] at e
    · simp [f,hi,hj] at e
    · exact congrArg Prod.fst (Sum.inl.inj (by simpa only [f,if_neg hi,if_neg hj] using e))
  · intro j
    by_cases h : j=skip
    · simp only [f,if_pos h]
      exact ⟨i0,rfl⟩
    · simp only [f,if_neg h]
      exact ⟨keep j h,away j h,neighbor_block pos u j⟩

theorem minimum {p : Nat} (big : 2<p) (prime : PrimeRuler.PrimeDivisor p)
    (x : Full p) (alive : Keep x) : HasNeighbors x := by
  have pos : 0<p := by omega
  cases x with
  | inr i =>
    refine ⟨fun j => .inl (i,j),fun a b e => congrArg Prod.snd (Sum.inl.inj e),?_⟩
    intro j
    exact ⟨Or.inl alive,rfl⟩
  | inl u =>
    by_cases i0 : u.1.val=0
    · have x0 : u.2.val≠0 := alive.resolve_left (by omega)
      refine ⟨fun j => .inl (neighbor pos u j),fun a b e => congrArg Prod.fst (Sum.inl.inj e),?_⟩
      intro j
      have valid := neighbor_block pos u j
      exact ⟨neighbor_kept pos u x0 j,fun eq => off_diagonal big prime u i0 x0 (by simpa only [←eq] using valid),valid⟩
    · by_cases x0 : u.2.val=0
      · let zero : Fin p := ⟨0,pos⟩
        apply use_apex pos u i0 zero
        · intro j ne
          exact Or.inl (fun eq => ne (Fin.ext eq))
        · intro j _ eq
          exact nonsquare_at_zero prime u i0 x0 (by simpa only [←eq] using neighbor_block pos u j)
      · apply use_apex pos u i0 u.1 (fun j _ => neighbor_kept pos u x0 j)
        intro j nj same
        exact nj (congrArg Prod.fst same).symm

#print axioms minimum
end Ramsey552.ApexEndpointNeighbors
