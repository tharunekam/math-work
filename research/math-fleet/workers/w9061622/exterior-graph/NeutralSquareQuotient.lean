module

public import SignedSquareQuotient

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The two orthogonal real characters in the zero eigenspace of the leave square. -/
def neutralSign (r : Fin 2) (a : Fin 4) : Int := squareSign (if r=0 then 2 else 3) a

/-- Matrix coefficient in the neutral characters, normalized by their squared norm. -/
def neutralQuotient (F : Family p s q) (i j : Fin p) (r t : Fin 2) : Int :=
  (isum (fun a => isum (fun b =>
    neutralSign r a*((squareBlock F i j a b).toNat : Int)*neutralSign t b)))/4

private def permEntry (f : Fin 4 → Fin 4) (r t : Fin 2) : Int :=
  (isum (fun a => neutralSign r a*neutralSign t (f a)))/4

private theorem selectValue (bits : Fin 4 → Bool) (a : Fin 4) (g : Fin 4 → Int)
    (h : ∀ b, bits b=true ↔ a=b) :
    isum (fun b => ((bits b).toNat : Int)*g b)=g a := by
  rw [isum_congr (g:=fun b => if b=a then g a else 0) (fun b => ?_),isum_delta]
  by_cases eq : b=a
  · subst b
    simp [(h a).mpr rfl]
  · simp [Bool.eq_false_iff.mpr (fun e => eq ((h b).mp e).symm),eq]

private theorem quotient_of_permutation (F : Family p s q) (i j : Fin p) (f : Fin 4 → Fin 4)
    (h : ∀ a b, squareBlock F i j a b=true ↔ f a=b) (r t : Fin 2) :
    neutralQuotient F i j r t=permEntry f r t := by
  unfold neutralQuotient permEntry
  congr 1
  apply isum_congr
  intro a
  simp only [Int.mul_assoc,isum_scale,selectValue _ _ _ (h a)]

private theorem zero_four : isum (fun _ : Fin 4 => (0:Int))=0 := by decide
private theorem zero_two : isum (fun _ : Fin 2 => (0:Int))=0 := by decide

private theorem quotient_of_empty (F : Family p s q) (i j : Fin p)
    (h : ∀ a b, squareBlock F i j a b=false) (r t : Fin 2) :
    neutralQuotient F i j r t=0 := by
  simp only [neutralQuotient,h,Bool.toNat_false,Int.natCast_zero,Int.mul_zero,Int.zero_mul,zero_four]
  rfl

private theorem etaTable (f : Fin 4 → Fin 4) : tableFour (f 0) (f 1) (f 2) (f 3)=f := by
  funext a
  have cases4 : ∀ a : Fin 4, a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide
  rcases cases4 a with rfl|rfl|rfl|rfl <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem finite_action : ∀ (x y z w : Fin 4), let f := tableFour x y z w
    (∀ a b, f a=f b → a=b) →
    (∀ a b, (a.val%2≠b.val%2 ↔ (f a).val%2≠(f b).val%2)) →
    (∀ a t, neutralSign t (f a)=isum (fun r => neutralSign r a*permEntry f r t)) ∧
    isum (fun r => isum (fun t => permEntry f r t*permEntry f r t))=2 := by
  dsimp only
  decide

private theorem permutation_data (f : Fin 4 → Fin 4) (d : Dihedral f) :
    (∀ a t, neutralSign t (f a)=isum (fun r => neutralSign r a*permEntry f r t)) ∧
    isum (fun r => isum (fun t => permEntry f r t*permEntry f r t))=2 := by
  have h := finite_action (f 0) (f 1) (f 2) (f 3)
  dsimp only at h
  rw [etaTable] at h
  exact h (fun _ _ e => d.1 e) d.2.2

theorem neutral_block_row (F : Family p s q) (i j : Fin p) (a : Fin 4) (t : Fin 2) :
    isum (fun b => ((squareBlock F i j a b).toNat : Int)*neutralSign t b)=
      isum (fun r => neutralSign r a*neutralQuotient F i j r t) := by
  rcases square_block_dihedral F i j with h|⟨f,d,h⟩
  · simp only [h,Bool.toNat_false,Int.natCast_zero,Int.zero_mul,quotient_of_empty F i j h,Int.mul_zero,zero_two,zero_four]
  · simp only [selectValue _ _ _ (h a),quotient_of_permutation F i j f h,(permutation_data f d).1]

theorem neutral_quotient_symmetric (F : Family p s q) (i j : Fin p) (r t : Fin 2) :
    neutralQuotient F i j r t=neutralQuotient F j i t r := by
  unfold neutralQuotient
  congr 1
  rw [isum_swap]
  apply isum_congr
  intro b
  apply isum_congr
  intro a
  have eq : squareBlock F i j a b=squareBlock F j i b a := F.symmetric _ _
  rw [eq]
  ac_rfl

theorem neutral_block_energy (F : Family p s q) (even : q%2=0) (i j : Fin p) :
    isum (fun r => isum (fun t => neutralQuotient F i j r t*neutralQuotient F j i t r))=
      2*((((if j=i then 1 else 0)+quotientAdj F i j):Nat):Int) := by
  have trans := fun (r t : Fin 2) => neutral_quotient_symmetric F j i t r
  simp only [trans]
  have row := square_row_count F even i j 0
  rcases square_block_dihedral F i j with h|⟨f,d,h⟩
  · simp only [h,Bool.toNat_false,sum_const,Nat.mul_zero] at row
    rw [←row]
    simp only [quotient_of_empty F i j h,Int.mul_zero,zero_two,Int.natCast_zero]
  · have count : finiteSum (fun b => (squareBlock F i j 0 b).toNat)=1 := by
      have ind (b : Fin 4) : (squareBlock F i j 0 b).toNat=(if b=f 0 then 1 else 0) := by
        by_cases eq : b=f 0
        · subst b
          simp [(h 0 _).mpr rfl]
        · simp [Bool.eq_false_iff.mpr (fun e => eq ((h 0 _).mp e).symm),eq]
      rw [sum_congr ind,sum_delta]
    rw [←row,count]
    simp only [quotient_of_permutation F i j f h,(permutation_data f d).2]
    decide

theorem neutral_quotient_traces (F : Family p s q) (even : q%2=0) :
    isum (fun i => isum (fun r => neutralQuotient F i i r r))=0 ∧
    isum (fun i => isum (fun j => isum (fun r => isum (fun t =>
      neutralQuotient F i j r t*neutralQuotient F j i t r))))=2*(p:Int)*(q+1) := by
  constructor
  · have diag (i : Fin p) : isum (fun r => neutralQuotient F i i r r)=0 := by
      obtain ⟨k,h⟩ := square_internal_alternating F even i
      simp only [quotient_of_permutation F i i _ h]
      cases k <;> decide
    rw [isum_congr diag]
    exact (show isum (fun _ : Fin p => ((0:Nat):Int))=0 by rw [←isum_cast,sum_const]; simp)
  · have energy (i j : Fin p) :
        isum (fun r => isum (fun t => neutralQuotient F i j r t*neutralQuotient F j i t r))=
        2*(signedQuotient F i j*signedQuotient F j i) := by
      rw [neutral_block_energy F even,←signed_quotient_square F even i j,
          signed_quotient_symmetric F j i]
    simp only [energy,isum_scale,(signed_quotient_traces F even).2]
    ac_rfl

noncomputable def neutralLift (F : Family p s q) (f : Fin p → Fin 2 → Int) (u : Fin (4*p)) : Int :=
  isum (fun t => neutralSign t (labelCoordinates F u).2 * f (labelCoordinates F u).1 t)

theorem neutralLift_label (F : Family p s q) (f : Fin p → Fin 2 → Int) (i : Fin p) (a : Fin 4) :
    neutralLift F f (F.label i a)=isum (fun t => neutralSign t a*f i t) := by
  simp [neutralLift,label_coordinates_label]

private theorem lift_one_block (F : Family p s q) (f : Fin 2 → Int) (i j : Fin p) (a : Fin 4) :
    isum (fun b => ((squareBlock F i j a b).toNat : Int)*isum (fun t => neutralSign t b*f t))=
    isum (fun r => neutralSign r a*isum (fun t => neutralQuotient F i j r t*f t)) := by
  simp only [←isum_scale]
  rw [isum_swap]
  calc
    _ = isum (fun t => f t * isum (fun b => ((squareBlock F i j a b).toNat : Int)*neutralSign t b)) := by
      apply isum_congr
      intro t
      rw [←isum_scale]
      exact isum_congr (fun _ => by ac_rfl)
    _ = isum (fun t => isum (fun r => neutralSign r a*(neutralQuotient F i j r t*f t))) := by
      simp only [neutral_block_row,←isum_scale]
      exact isum_congr (fun _ => isum_congr (fun _ => by ac_rfl))
    _ = _ := isum_swap _

/-- The two neutral square characters give an explicit integer matrix
description of the core adjacency restricted to the full neutral subspace. -/
theorem neutral_quotient_action (F : Family p s q) (f : Fin p → Fin 2 → Int) :
    action (coreAdj F) (neutralLift F f)=neutralLift F (fun i r =>
      isum (fun j => isum (fun t => neutralQuotient F i j r t*f j t))) := by
  funext u
  obtain ⟨i,a,rfl⟩ := F.cover u
  rw [neutralLift_label]
  unfold action
  rw [←core_label_isum F]
  simp only [neutralLift_label]
  change isum (fun j => isum (fun b => ((squareBlock F i j a b).toNat : Int)*
    isum (fun t => neutralSign t b*f j t)))=_
  simp only [lift_one_block]
  rw [isum_swap]
  exact isum_congr (fun _ => isum_scale _ _)

#print axioms neutral_quotient_action
#print axioms neutral_block_row
#print axioms neutral_quotient_symmetric
#print axioms neutral_quotient_traces

end Erdos552.ExteriorGraph
