prelude
import BinarySwitched

namespace Erdos77BinarySwitch
open Erdos77Binary

private theorem qzero (t : Nat) : quadratic t (origin (dim t)) = false := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [dim,origin,quadratic] using ih

private theorem dotzero (n : Nat) (u : Cube n) : dot n u (origin n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rcases u with ⟨p,u⟩; simp [origin,dot,ih]

private theorem addzero (n : Nat) : add n (origin n) (origin n) = origin n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Cube,origin,add,ih]

/-- Three mutually orthogonal pins, one first-coordinate unit in each of three pairs. -/
def pin (t : Nat) (a b c : Bool) : Cube (dim (t+3)) :=
  (a,false,b,false,c,false,origin (dim t))

private theorem pin_quad (t : Nat) (a b c : Bool) : quadratic (t+3) (pin t a b c) = false := by
  simp [pin,quadratic,qzero]

private theorem pin_dot (t : Nat) (a b c p q r : Bool) :
    dot (dim (t+3)) (pin t a b c) (pin t p q r) = ((a && p) ^^ ((b && q) ^^ (c && r))) := by
  simp [pin,dim,dot,dotzero]

private theorem pin_add (t : Nat) (a b c p q r : Bool) :
    add (dim (t+3)) (pin t a b c) (pin t p q r) =
      pin t (a ^^ p) (b ^^ q) (c ^^ r) := by
  simp [Cube,pin,dim,add,addzero]

def pinU (t : Nat) := pin t true false false
def pinV (t : Nat) := pin t false true false
def pinW (t : Nat) := pin t false false true

private theorem distinct (t : Nat) : pinU t ≠ pinV t ∧ pinU t ≠ pinW t ∧ pinV t ≠ pinW t := by
  simp [Cube,pinU,pinV,pinW,pin,dim]

private theorem nonzero_pins (t : Nat) : pinU t ≠ origin _ ∧ pinV t ≠ origin _ ∧ pinW t ≠ origin _ := by
  simp [Cube,pinU,pinV,pinW,pin,dim,origin]

theorem pins_blue (t : Nat) :
    Edge (t+3) false (pinU t) (pinV t) ∧ Edge (t+3) false (pinU t) (pinW t) ∧
    Edge (t+3) false (pinV t) (pinW t) := by
  obtain ⟨hu,hv,hw⟩ := nonzero_pins t
  obtain ⟨huv,huw,hvw⟩ := distinct t
  refine ⟨⟨hu,hv,huv,?_⟩,⟨hu,hw,huw,?_⟩,⟨hv,hw,hvw,?_⟩⟩ <;>
    simp [color,pinU,pinV,pinW,pin_quad,pin_dot]

def blueF (t : Nat) (x : Cube (dim (t+3))) : Int :=
  joint false false false (quadratic (t+3) x ^^ dot _ (pinU t) x)
    (quadratic (t+3) x ^^ dot _ (pinV t) x) (quadratic (t+3) x ^^ dot _ (pinW t) x)

theorem sharp_full_cube (t : Nat) : 8*total (dim (t+3)) (blueF t) =
    (2:Int)^(dim (t+3)) + 4*(2:Int)^(t+3) := by
  obtain ⟨huv,huw,hvw⟩ := distinct t
  have h := switched_raw_sum (t+3) (pinU t) (pinV t) (pinW t) huv huw hvw false false false
  change 8 * total _ (blueF t) = _ at h
  have row_eval (s : Bool) (u : Cube (dim (t+3))) : total (dim (t+3)) (row (t+3) s u) =
      phase s*(phase (quadratic (t+3) u)*(2:Int)^(t+3)) := by
    change total _ (fun x => phase s * character (t+3) u x) = _
    rw [sum_scale,quadratic_walsh]
  rw [h]
  simp only [row_eval,pinU,pinV,pinW,pin_add,pin_quad]
  simp [phase] <;> omega

private def raw (t : Nat) (x : Cube (dim (t+3))) : Prop :=
  color (t+3) (pinU t) x = false ∧ color (t+3) (pinV t) x = false ∧ color (t+3) (pinW t) x = false

def blueNeighbors (t : Nat) (x : Cube (dim (t+3))) : Prop :=
  Edge (t+3) false (pinU t) x ∧ Edge (t+3) false (pinV t) x ∧ Edge (t+3) false (pinW t) x

private theorem raw_origin (t : Nat) : raw t (origin _) := by
  simp [raw,color,pinU,pinV,pinW,pin_quad,qzero,dotzero]

private theorem raw_omits_pins (t : Nat) :
    ¬raw t (pinU t) ∧ ¬raw t (pinV t) ∧ ¬raw t (pinW t) := by
  simp [raw,color,pinU,pinV,pinW,pin_quad,pin_dot]

private theorem vertices_iff (t : Nat) (x : Cube (dim (t+3))) :
    blueNeighbors t x ↔ x ≠ origin _ ∧ raw t x := by
  obtain ⟨hu,hv,hw⟩ := nonzero_pins t
  obtain ⟨nu,nv,nw⟩ := raw_omits_pins t
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a.2.1,a.2.2.2,b.2.2.2,c.2.2.2⟩
  · rintro ⟨hx,h⟩
    have neu : pinU t ≠ x := fun e => nu (e.symm ▸ h)
    have nev : pinV t ≠ x := fun e => nv (e.symm ▸ h)
    have new : pinW t ≠ x := fun e => nw (e.symm ▸ h)
    exact ⟨⟨hu,hx,neu,h.1⟩,⟨hv,hx,nev,h.2.1⟩,⟨hw,hx,new,h.2.2⟩⟩

private noncomputable def bit (P : Prop) : Int := @ite Int P (Classical.propDecidable P) 1 0

private theorem raw_indicator (t : Nat) (x : Cube (dim (t+3))) : blueF t x = bit (raw t x) := by
  classical
  simp only [blueF, joint, bit, raw, color, pinU, pinV, pinW, pin_quad,Bool.false_xor]
  have ident (p q r : Bool) (d : Decidable (false=p ∧ false=q ∧ false=r))
      (e : Decidable (p=false ∧ q=false ∧ r=false)) :
      @ite Int _ d 1 0 = @ite Int _ e 1 0 := by
    cases d with
    | isTrue h =>
      cases e with
      | isTrue _ => rfl
      | isFalse k => exact (k ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩).elim
    | isFalse h =>
      cases e with
      | isTrue k => exact (h ⟨k.1.symm,k.2.1.symm,k.2.2.symm⟩).elim
      | isFalse _ => rfl
  apply ident

/-- At this actual blue triangle exactly the origin is lost on puncturing the cube.
The square-root correction in the uniform third-order upper bound is attained up to one vertex. -/
theorem sharp_blue_neighbors (t : Nat) : 8*mass (dim (t+3)) (blueNeighbors t) =
    (2:Int)^(dim (t+3)) + 4*(2:Int)^(t+3) - 8 := by
  have pt (x : Cube (dim (t+3))) : blueF t x + bit (x≠origin _) =
      1 + bit (blueNeighbors t x) := by
    rw [raw_indicator]
    by_cases hx : x=origin _
    · subst x
      simp [bit, vertices_iff, raw_origin]
    · by_cases h : raw t x <;> simp [bit, vertices_iff, hx, h]
  have h := congrArg (total (dim (t+3))) (funext pt)
  rw [sum_add,sum_add,total_one] at h
  change total (dim (t+3)) (blueF t) + mass (dim (t+3)) (fun x => x≠origin _) =
      (2:Int)^(dim (t+3))+mass (dim (t+3)) (blueNeighbors t) at h
  rw [vertices] at h
  have sharp := sharp_full_cube t
  omega

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.pins_blue
#print axioms Erdos77BinarySwitch.sharp_full_cube
#print axioms Erdos77BinarySwitch.sharp_blue_neighbors
