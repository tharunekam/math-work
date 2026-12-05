prelude
import BinaryAntipodal
import RamseyCubeEnum
import RamseyCliqueEnergy

namespace Erdos77Antipodal

open Erdos77Binary Erdos77BinarySwitch Erdos77CubeEnum

noncomputable local instance (n : Nat) : DecidableEq (Cube n) := Classical.typeDecidableEq _

private def walsh (n : Nat) (u x : Cube n) := phase (dot n u x)
private def weight : Option Bool → Int | none => 0 | some b => phase b
private def live : Option Bool → Int | none => 0 | some _ => 1

private theorem xor_zero (n : Nat) (u v : Cube n) : add n u v=origin n ↔ u=v := by
  induction n with
  | zero => cases u; cases v; simp [add,origin]
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    cases p <;> cases q <;> simp [Cube,add,origin,ih]

/-- Orthogonality of the complete binary Walsh table in every dimension, including odd dimensions. -/
theorem tail_gram (n : Nat) (u v : Cube n) :
    total n (fun x => walsh n u x*walsh n v x) = if u=v then (2:Int)^n else 0 := by
  classical
  by_cases same : u=v
  · subst v
    have one (x : Cube n) : walsh n u x*walsh n u x=1 := by
      unfold walsh
      cases dot n u x <;> rfl
    rw [funext one,total_one,if_pos rfl]
  · rw [if_neg same]
    have product (x : Cube n) : walsh n u x*walsh n v x = phase (false ^^ dot n (add n u v) x) := by
      unfold walsh
      rw [dot_xor]
      cases dot n u x <;> cases dot n v x <;> rfl
    rw [funext product]
    exact total_character n false _ (fun eq => same ((xor_zero n u v).mp eq))

private def table (n i j : Nat) := walsh n (decode n j) (decode n i)

private theorem decode_inj {n i j : Nat} (hi : i<2^n) (hj : j<2^n) (eq : decode n i=decode n j) : i=j := by
  have val := congrArg (encode n) eq
  simpa only [encode_decode hi,encode_decode hj] using val

private theorem table_gram {n x y : Nat} (hx : x<2^n) (hy : y<2^n) :
    Erdos77TripleEnergy.total (2^n) (fun i => table n i x*table n i y) =
      if x=y then ((2^n:Nat):Int) else 0 := by
  change Erdos77TripleEnergy.total (2^n) (fun i => walsh n (decode n x) (decode n i)*walsh n (decode n y) (decode n i))=_
  rw [total_decode n (fun z => walsh n (decode n x) z*walsh n (decode n y) z),tail_gram]
  by_cases eq : x=y
  · subst y; simp
  · rw [if_neg eq,if_neg (fun h => eq (decode_inj hx hy h))]

private theorem sign_of_edge {n : Nat} {u v : Cube n} {b d c : Bool}
    (edge : Edge n c (b,u) (d,v)) : walsh n v u=phase c*(phase b*phase d) := by
  have col := edge.2.2.2
  change (((b ^^ d) ^^ dot n u v))=c at col
  unfold walsh
  rw [dot_comm n v u]
  cases b <;> cases d <;> cases h : dot n u v <;> cases c <;> simp_all [phase]

def chosenSize (n : Nat) (sheets : Cube n → Option Bool) := total n (fun x => live (sheets x))

/-- In the actual antipodal graph, a homogeneous choice of one sheet per active tail has
at most sqrt(2^n)+2 vertices. The square formulation applies to all tail dimensions. -/
theorem chosen_clique_bound (n : Nat) (sel : Cube n → Option Bool) (c : Bool)
    (hom : ∀ x y, x≠y → ∀ d e, sel x=some d → sel y=some e → Edge n c (d,x) (e,y))
    (size : 2≤chosenSize n sel) :
    (chosenSize n sel-2)*(chosenSize n sel-2)≤(2:Int)^n := by
  let v (i : Nat) := weight (sel (decode n i))
  have energy : Erdos77TripleEnergy.total (2^n) (fun i => v i*v i)=chosenSize n sel := by
    change Erdos77TripleEnergy.total (2^n) (fun i => weight (sel (decode n i))*weight (sel (decode n i)))=_
    rw [total_decode n (fun z => weight (sel z)*weight (sel z))]
    change total n (fun x => weight (sel x)*weight (sel x))=total n (fun x => live (sel x))
    apply congrArg (total n)
    funext x
    cases h : sel x with
    | none => rfl
    | some d => cases d <;> rfl
  have ternary (i : Nat) (_ : i<2^n) : v i=0 ∨ v i=1 ∨ v i= -1 := by
    dsimp only [v]
    cases h : sel (decode n i) with
    | none => exact Or.inl rfl
    | some d => cases d <;> simp [weight,phase]
  have diagonal (i : Nat) (_ : i<2^n) : table n i i=1 ∨ table n i i= -1 := by
    unfold table walsh
    cases dot n (decode n i) (decode n i) <;> decide
  have sign : phase c=1 ∨ phase c= -1 := by cases c <;> decide
  have uniform (i j : Nat) (hi : i<2^n) (hj : j<2^n) (ne : i≠j) (vi : v i≠0) (vj : v j≠0) :
      table n i j=phase c*(v i*v j) := by
    have distinct : decode n i≠decode n j := fun eq => ne (decode_inj hi hj eq)
    cases si : sel (decode n i) with
    | none => exact False.elim (vi (by simp [v,si,weight]))
    | some d =>
      cases sj : sel (decode n j) with
      | none => exact False.elim (vj (by simp [v,sj,weight]))
      | some e =>
        have he := hom _ _ distinct d e si sj
        simpa only [table,v,si,sj,weight] using sign_of_edge he
  have bound := Erdos77CliqueEnergy.clique_squared_bound (table n) v (phase c) sign ternary diagonal
    (fun _ hx _ hy => table_gram hx hy) uniform (by rw [energy]; exact size)
  dsimp only at bound
  rw [energy] at bound
  simpa using bound

theorem chosenSize_eq_mass (n : Nat) (sel : Cube n → Option Bool) :
    chosenSize n sel=mass n (fun x => sel x≠none) := by
  classical
  change total n (fun x => live (sel x))=total n (fun x => @ite Int (sel x≠none) (Classical.propDecidable _) 1 0)
  apply congrArg (total n)
  funext x
  cases sel x <;> simp [live]

end Erdos77Antipodal

#print axioms Erdos77Antipodal.tail_gram
#print axioms Erdos77Antipodal.chosen_clique_bound

#print axioms Erdos77Antipodal.chosenSize_eq_mass
