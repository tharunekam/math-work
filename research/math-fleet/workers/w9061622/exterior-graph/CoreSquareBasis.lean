module

public import CoreLeaveModes
public import CoreLabelEnumeration

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

noncomputable def labelCoordinates (F : Family p s q) (u : Fin (4*p)) : Fin p × Fin 4 :=
  ⟨(F.cover u).choose,(F.cover u).choose_spec.choose⟩

theorem label_coordinates_spec (F : Family p s q) (u : Fin (4*p)) :
    F.label (labelCoordinates F u).1 (labelCoordinates F u).2=u :=
  (F.cover u).choose_spec.choose_spec

theorem label_coordinates_label (F : Family p s q) (i : Fin p) (j : Fin 4) :
    labelCoordinates F (F.label i j)=(i,j) := by
  have eq := core_label_injective F (label_coordinates_spec F (F.label i j))
  exact Prod.ext eq.1 eq.2

/-- Rows are the constant, alternating, and two remaining orthogonal
characters on the four cyclically labelled vertices. -/
def squareSign (r j : Fin 4) : Int :=
  if r=0 then 1 else if r=1 then (if j.val%2=0 then 1 else -1)
  else if r=2 then (if j.val<2 then 1 else -1) else if j=0 ∨ j=3 then 1 else -1

def squareEigenvalue (r : Fin 4) : Int := if r=0 then 2 else if r=1 then -2 else 0

noncomputable def squareBasis (F : Family p s q) (i : Fin p) (r : Fin 4) (u : Fin (4*p)) : Int :=
  if (labelCoordinates F u).1=i then squareSign r (labelCoordinates F u).2 else 0

theorem squareBasis_label (F : Family p s q) (i k : Fin p) (r j : Fin 4) :
    squareBasis F i r (F.label k j)=(if k=i then squareSign r j else 0) := by
  unfold squareBasis
  rw [label_coordinates_label]

private theorem sign_eigen : ∀ r j : Fin 4,
    squareSign r (firstOppositeParity j)+squareSign r (secondOppositeParity j) =
      squareEigenvalue r*squareSign r j := by decide

private theorem sign_rows : ∀ r t : Fin 4, isum (fun j => squareSign r j*squareSign t j) =
    if r=t then 4 else 0 := by decide

private theorem sign_columns : ∀ j k : Fin 4, isum (fun r => squareSign r j*squareSign r k) =
    if j=k then 4 else 0 := by decide

theorem squareBasis_mode (F : Family p s q) (i : Fin p) (r : Fin 4) :
    IsLeaveMode F (squareEigenvalue r) (squareBasis F i r) := by
  funext u
  obtain ⟨k,j,rfl⟩ := F.cover u
  rw [leave_action_on_square]
  simp only [squareBasis_label]
  by_cases h : k=i
  · simp only [if_pos h]
    exact sign_eigen r j
  · simp [h]

private theorem sum_zero_int {n : Nat} : isum (fun _ : Fin n => (0:Int))=0 := by
  have eq := isum_cast (fun _ : Fin n => 0)
  rw [sum_const,Nat.mul_zero] at eq
  exact eq.symm

/-- The four vectors per selected component have their exact dot products
in the actual host labeling. Their squared norms are four. -/
theorem squareBasis_inner (F : Family p s q) (i k : Fin p) (r t : Fin 4) :
    inner (squareBasis F i r) (squareBasis F k t) =
      if i=k ∧ r=t then 4 else 0 := by
  unfold inner
  rw [←core_label_isum F]
  let value : Int := if i=k ∧ r=t then 4 else 0
  calc _ = isum (fun d => if d=i then value else 0) := by
             apply isum_congr
             intro d
             simp only [squareBasis_label]
             by_cases di : d=i
             · subst d
               by_cases ik : i=k
               · simp [ik,value,sign_rows]
               · simp [ik,value,sum_zero_int]
             · simp [di,sum_zero_int]
       _ = _ := isum_delta i value

/-- Integral coordinates of a vertex vector in the four sign rows. -/
def squareCoordinate (F : Family p s q) (x : Fin (4*p) → Int) (i : Fin p) (r : Fin 4) : Int :=
  isum (fun j => squareSign r j*x (F.label i j))

theorem squareBasis_coefficient (F : Family p s q) (x : Fin (4*p) → Int) (i : Fin p) (r : Fin 4) :
    inner (squareBasis F i r) x=squareCoordinate F x i r := by
  unfold inner
  rw [←core_label_isum F]
  calc _ = isum (fun k => if k=i then squareCoordinate F x i r else 0) := by
             apply isum_congr
             intro k
             simp only [squareBasis_label]
             by_cases h : k=i
             · subst k; simp [squareCoordinate]
             · simp [h,sum_zero_int]
       _ = _ := isum_delta _ _

/-- Reconstruct every core coordinate after multiplying by four. Thus the
orthogonal p+p+2p vectors span all rational core vectors. -/
theorem squareBasis_reconstruct (F : Family p s q) (x : Fin (4*p) → Int) (i : Fin p) (j : Fin 4) :
    isum (fun r => squareCoordinate F x i r*squareSign r j)=4*x (F.label i j) := by
  unfold squareCoordinate
  calc _ = isum (fun r => isum (fun k => x (F.label i k)*(squareSign r k*squareSign r j))) := by
             apply isum_congr
             intro r
             rw [Int.mul_comm,←isum_scale]
             apply isum_congr
             intro k
             grind only
       _ = isum (fun k => isum (fun r => x (F.label i k)*(squareSign r k*squareSign r j))) := isum_swap _
       _ = isum (fun k => if k=j then 4*x (F.label i j) else 0) := by
             apply isum_congr
             intro k
             rw [isum_scale,sign_columns]
             by_cases h : k=j
             · subst j; simp [Int.mul_comm]
             · simp [h]
       _ = _ := isum_delta _ _

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.squareBasis_mode
#print axioms Erdos552.ExteriorGraph.squareBasis_inner
#print axioms Erdos552.ExteriorGraph.squareBasis_coefficient
#print axioms Erdos552.ExteriorGraph.squareBasis_reconstruct
