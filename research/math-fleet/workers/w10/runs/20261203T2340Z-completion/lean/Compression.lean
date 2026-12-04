namespace Packing35

def cellOfCode (n : ℕ) : CellId := ⟨n % 1225, Nat.mod_lt _ (by decide)⟩
def slotOfCode (n : ℕ) : Slot :=
  (⟨(n/132)%33,Nat.mod_lt _ (by decide)⟩, ⟨(n/4)%33,Nat.mod_lt _ (by decide)⟩,
   ⟨(n/2)%2,Nat.mod_lt _ (by decide)⟩, ⟨n%2,Nat.mod_lt _ (by decide)⟩)
def shortCell (n : ℕ) : Fin 1224 := ⟨n%1224,Nat.mod_lt _ (by decide)⟩
def stage15 (n : ℕ) : Fin 15 := ⟨n%15,Nat.mod_lt _ (by decide)⟩
def stage14 (n : ℕ) : Fin 14 := ⟨n%14,Nat.mod_lt _ (by decide)⟩

def unpackTag (n : ℕ) : Primitive :=
  let u := n/8%8192
  let v := n/65536
  match n%8 with
  | 0 => .cover (cellOfCode u)
  | 1 => .conflict (slotOfCode u) (slotOfCode v)
  | 2 => .tileHole (slotOfCode u) (cellOfCode v)
  | 3 => .seed (cellOfCode u)
  | 4 => .carry (shortCell u) (stage15 v)
  | 5 => .step (shortCell u) (stage14 v)
  | _ => .overflow (shortCell u)

instance (q : Primitive) : Decidable q.valid := by
  cases q <;> unfold Primitive.valid <;> infer_instance

def checkedTag (n : ℕ) : Primitive :=
  if (unpackTag n).valid then unpackTag n else .cover 0

theorem checkedTag_valid (n : ℕ) : (checkedTag n).valid := by
  unfold checkedTag
  split
  next h => exact h
  next => trivial

end Packing35
