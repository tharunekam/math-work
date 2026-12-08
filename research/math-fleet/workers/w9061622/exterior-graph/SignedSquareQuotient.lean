module

public import CoreSquareBasis
public import RegularSquareQuotient

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

def alternatingRow (F : Family p s q) (i j : Fin p) (a : Fin 4) : Int :=
  isum (fun b => ((squareBlock F i j a b).toNat : Int)*squareSign 1 b)

/-- Coefficient of the alternating character in the actual core adjacency block. -/
def signedQuotient (F : Family p s q) (i j : Fin p) : Int := alternatingRow F i j 0

private theorem alternating_eval (f : Fin 4 → Bool) (a : Fin 4)
    (h : ∀ b, f b=true ↔ a=b) :
    isum (fun b => ((f b).toNat : Int)*squareSign 1 b)=squareSign 1 a := by
  rw [isum_congr (g:=fun b => if b=a then squareSign 1 a else 0) (fun b => ?_),isum_delta]
  by_cases eq : b=a
  · subst b
    simp [(h a).mpr rfl]
  · simp [Bool.eq_false_iff.mpr (fun e => eq ((h b).mp e).symm),eq]

private theorem parity_sign : ∀ a x y : Fin 4,
    ((0:Nat)≠a.val%2 ↔ x.val%2≠y.val%2) →
    squareSign 1 y=squareSign 1 x*squareSign 1 a := by decide

private theorem sign_square : ∀ b : Fin 4, squareSign 1 b*squareSign 1 b=1 := by decide

theorem signed_block_row (F : Family p s q) (i j : Fin p) (a : Fin 4) :
    isum (fun b => ((squareBlock F i j a b).toNat : Int)*squareSign 1 b)=
      signedQuotient F i j*squareSign 1 a := by
  unfold signedQuotient alternatingRow
  rcases square_block_dihedral F i j with empty|⟨f,d,h⟩
  · simp only [empty,Bool.toNat_false,Int.natCast_zero,Int.zero_mul]
    have z : isum (fun _ : Fin 4 => (0:Int))=0 := by decide
    rw [z,Int.zero_mul]
  · rw [alternating_eval _ _ (h a),alternating_eval _ _ (h 0)]
    exact parity_sign _ _ _ (d.2.2 0 a)

private theorem signed_of_edge (F : Family p s q) (i j : Fin p) (a b : Fin 4)
    (edge : squareBlock F i j a b=true) : signedQuotient F i j=squareSign 1 b*squareSign 1 a := by
  rcases square_block_dihedral F i j with empty|⟨f,_,h⟩
  · rw [empty] at edge
    contradiction
  · have eq := signed_block_row F i j a
    rw [alternating_eval _ _ (h a),(h _ _).mp edge] at eq
    calc
      _ = signedQuotient F i j*(squareSign 1 a*squareSign 1 a) := by rw [sign_square,Int.mul_one]
      _ = _ := by rw [←Int.mul_assoc,←eq]

private theorem signed_empty (F : Family p s q) (i j : Fin p)
    (h : ∀ a b, squareBlock F i j a b=false) : signedQuotient F i j=0 := by
  unfold signedQuotient alternatingRow
  simp only [h,Bool.toNat_false,Int.natCast_zero,Int.zero_mul]
  decide

theorem signed_quotient_symmetric (F : Family p s q) (i j : Fin p) :
    signedQuotient F i j=signedQuotient F j i := by
  rcases square_block_dihedral F i j with empty|⟨f,_,h⟩
  · rw [signed_empty F i j empty,signed_empty F j i (fun a b => (F.symmetric _ _).trans (empty b a))]
  · have edge := (h 0 (f 0)).mpr rfl
    rw [signed_of_edge F i j 0 _ edge,signed_of_edge F j i _ 0 ((F.symmetric _ _).trans edge),Int.mul_comm]

theorem signed_quotient_diagonal (F : Family p s q) (even : q%2=0) (i : Fin p) :
    signedQuotient F i i= -1 := by
  obtain ⟨k,h⟩ := square_internal_alternating F even i
  rw [signed_of_edge F i i 0 _ ((h 0 _).mpr rfl)]
  cases k <;> decide

theorem signed_quotient_square (F : Family p s q) (even : q%2=0) (i j : Fin p) :
    signedQuotient F i j*signedQuotient F i j=
      (((if j=i then 1 else 0)+quotientAdj F i j : Nat) : Int) := by
  by_cases eq : j=i
  · subst j
    simp [signed_quotient_diagonal F even,(quotient_simple F).1]
  · rcases square_block_dihedral F i j with empty|⟨f,_,h⟩
    · have no : ¬Joined F i j := by rintro ⟨_,a,b,ed⟩; rw [empty] at ed; contradiction
      simp [signed_empty F i j empty,quotientAdj,no,eq]
    · have edge := (h 0 (f 0)).mpr rfl
      have yes : Joined F i j := ⟨Ne.symm eq,0,f 0,edge⟩
      rw [signed_of_edge F i j 0 _ edge]
      have zero : squareSign 1 0=1 := rfl
      simp [zero,quotientAdj,yes,eq,sign_square]

theorem signed_quotient_row_energy (F : Family p s q) (even : q%2=0) (i : Fin p) :
    isum (fun j => signedQuotient F i j*signedQuotient F i j)=(q+1 : Nat) := by
  rw [isum_congr (fun j => signed_quotient_square F even i j),←isum_cast,sum_add,sum_delta,
    square_quotient_regular F even,Nat.add_comm]

private theorem integer_constant {n : Nat} (c : Int) :
    isum (fun _ : Fin n => c)=n*c := by
  have ones := isum_cast (fun _ : Fin n => 1)
  rw [sum_const] at ones
  simp only [Nat.mul_one,Int.natCast_one] at ones
  rw [show (fun _ : Fin n => c)=(fun _ : Fin n => c*(1:Int)) from funext (fun _ => (Int.mul_one _).symm),
    isum_scale,←ones,Int.mul_comm]

theorem signed_quotient_traces (F : Family p s q) (even : q%2=0) :
    isum (fun i => signedQuotient F i i)= -(p:Int) ∧
    isum (fun i => isum (fun j => signedQuotient F i j*signedQuotient F j i))=(p:Int)*(q+1) := by
  constructor
  · rw [isum_congr (signed_quotient_diagonal F even),integer_constant]
    omega
  · have changeRow (i : Fin p) : isum (fun j => signedQuotient F i j*signedQuotient F j i)=((q+1:Nat):Int) := by
      rw [isum_congr (fun j => congrArg (signedQuotient F i j * ·) (signed_quotient_symmetric F j i)),
          signed_quotient_row_energy F even]
    rw [isum_congr changeRow,integer_constant,Int.natCast_add,Int.natCast_one]

noncomputable def alternatingLift (F : Family p s q) (f : Fin p → Int) (u : Fin (4*p)) : Int :=
  squareSign 1 (labelCoordinates F u).2*f (labelCoordinates F u).1

theorem alternatingLift_label (F : Family p s q) (f : Fin p → Int) (i : Fin p) (a : Fin 4) :
    alternatingLift F f (F.label i a)=squareSign 1 a*f i := by
  simp [alternatingLift,label_coordinates_label]

/-- The signed integer quotient is the core adjacency restricted to its
alternating square subspace, in the canonical square labels. -/
theorem signed_quotient_action (F : Family p s q) (f : Fin p → Int) :
    action (coreAdj F) (alternatingLift F f)=
      alternatingLift F (fun i => isum (fun j => signedQuotient F i j*f j)) := by
  funext u
  obtain ⟨i,a,rfl⟩ := F.cover u
  rw [alternatingLift_label]
  unfold action
  rw [←core_label_isum F,←isum_scale]
  apply isum_congr
  intro j
  simp only [alternatingLift_label]
  change isum (fun b => ((squareBlock F i j a b).toNat : Int)*(squareSign 1 b*f j))=_
  calc
    _ = isum (fun b => f j*(((squareBlock F i j a b).toNat : Int)*squareSign 1 b)) := by
      apply isum_congr
      intro b
      ac_rfl
    _ = _ := by rw [isum_scale,signed_block_row]; ac_rfl

#print axioms signed_quotient_symmetric
#print axioms signed_quotient_traces
#print axioms signed_quotient_action

end Erdos552.ExteriorGraph
