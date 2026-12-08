/-! A small self-contained kernel certificate for arbitrary subfamilies of
the Erdős 19 six-triple pencil. The shared point is 12. All other points are
paired consecutively. Colors take values in the actual thirteen-color type. -/
namespace E19PencilMap

def spokes : List Nat := [4099,4108,4144,4288,4864,7168]
def lines : List Nat :=
  spokes ++ (List.range 13).flatMap fun i =>
    ((List.range i).map fun j => 2^i + 2^j).filter fun e => !(spokes.any fun s => (s &&& e) == e)

def label (m : Nat) : Fin 13 :=
  ⟨((List.range 12).filter m.testBit).sum % 13,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
private theorem checked : lines.all (fun x => lines.all fun y =>
    x == y || (x &&& y) == 0 || label x != label y) = true := by decide +kernel

theorem conflict {x y : Nat} (hx : x ∈ lines) (hy : y ∈ lines)
    (different : x ≠ y) (overlap : x &&& y ≠ 0) : label x ≠ label y := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp checked x hx) y hy
  simpa [different,overlap] using row

theorem restrict {F : Type} (encode : F → Nat) (belongs : ∀ a, encode a ∈ lines)
    (faithful : ∀ a b, encode a = encode b → a = b)
    (meet : F → F → Prop) (overlap : ∀ a b, meet a b → encode a &&& encode b ≠ 0) :
    ∃ c : F → Fin 13, ∀ a b, a ≠ b → meet a b → c a ≠ c b :=
  ⟨fun a => label (encode a),fun a b ne h => conflict (belongs a) (belongs b)
    (fun eq => ne (faithful a b eq)) (overlap a b h)⟩

end E19PencilMap
#print axioms E19PencilMap.conflict
#print axioms E19PencilMap.restrict
