import PrimeBoundary

/-! Exact finite-order and ordinary regular-degree encodings for the boundary graphs. -/
namespace Ramsey552.BoundaryOrder
open PrimeBoundary

def slotAt {p : Nat} (i : Fin p) (u : Fin (p+1)) : Sum {j : Fin p // j≠i} Bool :=
  if h:u.val<p then
    let j : Fin p := ⟨u.val,h⟩
    if e:j=i then .inr false else .inl ⟨j,e⟩
  else .inr true

def slotSerial {p : Nat} (i : Fin p) : Sum {j : Fin p // j≠i} Bool→Fin (p+1)
  | .inl j => ⟨j.val.val,by have:=j.val.isLt;omega⟩
  | .inr false => ⟨i.val,by have:=i.isLt;omega⟩
  | .inr true => ⟨p,by omega⟩

private theorem serial_at {p : Nat} (i : Fin p) (u : Fin (p+1)) :
    slotSerial i (slotAt i u)=u := by
  apply Fin.ext
  by_cases h:u.val<p
  · simp only [slotAt,dif_pos h]
    split
    · rename_i e
      exact (congrArg Fin.val e).symm
    · rfl
  · simp only [slotAt,dif_neg h,slotSerial]
    have:=u.isLt
    omega

private theorem at_serial {p : Nat} (i : Fin p) (u : Sum {j : Fin p // j≠i} Bool) :
    slotAt i (slotSerial i u)=u := by
  cases u with
  | inl j =>
    rcases j with ⟨j,h⟩
    simp [slotSerial,slotAt,j.isLt,h]
  | inr b => cases b <;> simp [slotSerial,slotAt,i.isLt]

/-- Every vertex has exactly p+1 neighbors. -/
theorem degree {p : Nat} (big : 1<p) (prime : PrimeProduct p) (x : Vertex p) :
    ∃ code : Fin (p+1)→Vertex p, (∀ a b,code a=code b→a=b) ∧ ∀ y,Adj big prime x y ↔ ∃ a,code a=y := by
  obtain ⟨code,inj,image⟩:=slots big prime x
  refine ⟨fun i=>code (slotAt x.1.2 i),?_,?_⟩
  · intro a b h
    have eq:=congrArg (slotSerial x.1.2) (inj _ _ h)
    simpa only [serial_at] using eq
  · intro y
    rw [image]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨slotSerial x.1.2 a,by simpa only [at_serial] using ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,ha⟩

private def layer {p : Nat} (x : Bool × Fin p) : Fin (2*p) :=
  ⟨if x.1 then p+x.2.val else x.2.val,by have:=x.2.isLt;split <;> omega⟩

private def unlayer {p : Nat} (z : Fin (2*p)) : Bool × Fin p :=
  if h:z.val<p then (false,⟨z.val,h⟩) else (true,⟨z.val-p,by have:=z.isLt;omega⟩)

private theorem layer_inverse {p : Nat} (x : Bool × Fin p) : unlayer (layer x)=x := by
  rcases x with ⟨b,i⟩
  cases b
  · simp [unlayer,layer,i.isLt]
  · have h : ¬p+i.val<p := by omega
    simp [unlayer,layer,h]

private theorem inverse_layer {p : Nat} (z : Fin (2*p)) : layer (unlayer z)=z := by
  apply Fin.ext
  by_cases h:z.val<p <;> simp [unlayer,layer,h] <;> omega

/-- The mixed-radix index of the class and the fiber identifies the graph
with exactly (2p)² vertices. -/
def index {p : Nat} (x : Vertex p) : Fin ((2*p)^2) :=
  ⟨(layer x.2).val+(layer x.1).val*(2*p),by
    have b := Nat.mul_le_mul_right (2*p) (show (layer x.1).val+1≤2*p from (layer x.1).isLt)
    rw [Nat.add_mul,Nat.one_mul] at b
    have := (layer x.2).isLt
    simp only [Nat.pow_two]
    omega⟩

def decode {p : Nat} (pos : 0<p) (z : Fin ((2*p)^2)) : Vertex p :=
  (unlayer ⟨z.val/(2*p),(Nat.div_lt_iff_lt_mul (by omega : 0<2*p)).mpr (by simpa [Nat.pow_two] using z.isLt)⟩,
   unlayer ⟨z.val%(2*p),Nat.mod_lt _ (by omega)⟩)

theorem decode_index {p : Nat} (pos : 0<p) (x : Vertex p) : decode pos (index x)=x := by
  have hp : 0<2*p := by omega
  apply Prod.ext
  · change unlayer _=x.1
    rw [←layer_inverse x.1]
    apply congrArg unlayer
    apply Fin.ext
    dsimp only [index]
    rw [Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (layer x.2).isLt,Nat.zero_add]
  · change unlayer _=x.2
    rw [←layer_inverse x.2]
    apply congrArg unlayer
    apply Fin.ext
    dsimp only [index]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (layer x.2).isLt]

theorem index_decode {p : Nat} (pos : 0<p) (z : Fin ((2*p)^2)) : index (decode pos z)=z := by
  apply Fin.ext
  simp only [index,decode,inverse_layer]
  rw [Nat.mul_comm (z.val/(2*p))]
  exact Nat.mod_add_div _ _

/-- A simple C4-free graph on precisely (2p)² vertices, regular of degree p+1. -/
theorem attained {p : Nat} (big : 1<p) (prime : PrimeProduct p) :
    ∃ E : Fin ((2*p)^2)→Fin ((2*p)^2)→Prop,
      (∀ x y,E x y→E y x) ∧ (∀ x,¬E x x) ∧
      (∀ x y z w,x≠y→E x z→E y z→E x w→E y w→z=w) ∧
      ∀ x,∃ code : Fin (p+1)→Fin ((2*p)^2), (∀ a b,code a=code b→a=b) ∧
        ∀ y,E x y ↔ ∃ a,code a=y := by
  let pos : 0<p := by omega
  let D := decode pos
  have direct (x : Fin ((2*p)^2)) : index (D x)=x := index_decode pos x
  have back (x : Vertex p) : D (index x)=x := decode_index pos x
  have D_inj {x y} (e : D x=D y) : x=y := (direct x).symm.trans ((congrArg index e).trans (direct y))
  have I_inj {x y : Vertex p} (e : index x=index y) : x=y := (back x).symm.trans ((congrArg D e).trans (back y))
  refine ⟨fun x y=>Adj big prime (D x) (D y),fun _ _ h=>symmetric big prime h,
    fun x=>loopless big prime (D x),fun _ _ _ _ xy xz yz xw yw=>
    D_inj (common_unique big prime (fun e=>xy (D_inj e)) xz yz xw yw),?_⟩
  intro x
  obtain ⟨f,inj,image⟩:=degree big prime (D x)
  refine ⟨fun a=>index (f a),fun a b h=>inj a b (I_inj h),?_⟩
  intro y
  change Adj big prime (D x) (D y) ↔ ∃ a,index (f a)=y
  rw [image]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(congrArg index ha).trans (direct y)⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    exact (back _).symm.trans (congrArg D ha)

#print axioms degree
#print axioms decode_index
#print axioms index_decode
#print axioms attained
end Ramsey552.BoundaryOrder
