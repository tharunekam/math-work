import TuranComparison

/-! Count each unordered edge once by exposing vertices in increasing order. -/
namespace Ramsey552.UnorderedCount
open Ramsey552.EdgePentagons Ramsey552.HostDeletion Ramsey552.CutIncidence

def upper : Nat → (Nat→Nat→Int) → Int
  | 0,_ => 0
  | n+1,w => upper n w+total n (fun i => w i n)

private theorem total_add (n : Nat) (f g : Nat→Int) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

private theorem total_congr (n : Nat) (f g : Nat→Int) (eq : ∀i<n,f i=g i) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => eq i (by omega)),eq n (by omega)]

theorem twice_upper (n : Nat) (w : Nat→Nat→Int) (symm : ∀i j,w i j=w j i) (diag : ∀i,w i i=0) :
    total n (fun i => total n (w i))=2*upper n w := by
  induction n with
  | zero => simp [total,upper]
  | succ n ih =>
    change total n (fun i=>total n (w i)+w i n)+(total n (w n)+w n n)=_
    have col := total_congr n (w n) (fun i=>w i n) (fun i _=>symm n i)
    rw [total_add,ih,diag,col,upper]
    omega

noncomputable def incidence {n : Nat} (g : Graph (Fin n)) (i j : Nat) : Int :=
  if hi:i<n then if hj:j<n then inc g ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

noncomputable def edges {n : Nat} (g : Graph (Fin n)) : Int := upper n (incidence g)

private theorem incidence_symm {n : Nat} (g : Graph (Fin n)) (i j : Nat) :
    incidence g i j=incidence g j i := by
  classical
  by_cases hi:i<n <;> by_cases hj:j<n <;> simp [incidence,hi,hj]
  by_cases e:g.adj ⟨i,hi⟩ ⟨j,hj⟩
  · simp [inc,e,g.symm e]
  · have back : ¬g.adj ⟨j,hj⟩ ⟨i,hi⟩ := fun h=>e (g.symm h)
    simp [inc,e,back]

private theorem incidence_diag {n : Nat} (g : Graph (Fin n)) (i : Nat) : incidence g i i=0 := by
  classical
  by_cases hi:i<n <;> simp [incidence,hi,inc,g.loopless]

theorem directed_twice {n : Nat} (g : Graph (Fin n)) : TuranComparison.directed g=2*edges g := by
  rw [edges,←twice_upper n (incidence g) (incidence_symm g) (incidence_diag g)]
  unfold TuranComparison.directed HostDeletion.edges nbr sumF
  apply total_congr
  intro i hi
  rw [dif_pos hi]
  apply total_congr
  intro j hj
  simp only [id_eq,incidence,dif_pos hi,dif_pos hj]

#print axioms twice_upper
#print axioms directed_twice
end Ramsey552.UnorderedCount
