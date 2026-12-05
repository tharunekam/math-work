import FleetHelpers.GiraudLocal

namespace FleetHelpers.GiraudLocal

/-- Colors occupy slots 0--3 and the six distinct pairs occupy slots 4--9 in
lexicographic order. The diagonal value is unused. -/
def colorSlot (i : Fin 4) : Fin 10 := ⟨i.val,by omega⟩

def pairSlot (i j : Fin 4) : Fin 10 :=
  match min i.val j.val, max i.val j.val with
  | 0, 1 => 4
  | 0, 2 => 5
  | 0, 3 => 6
  | 1, 2 => 7
  | 1, 3 => 8
  | 2, 3 => 9
  | _, _ => 4

/-- Restrict any coloring and pair labeling to an ordered four-tuple. -/
def readMask {V : Type*} (χ : V → Bool) (cell : V → V → Bool) (v : Fin 4 → V)
    (slot : Fin 10) : Bool :=
  match slot.val with
  | 0 => χ (v 0)
  | 1 => χ (v 1)
  | 2 => χ (v 2)
  | 3 => χ (v 3)
  | 4 => cell (v 0) (v 1)
  | 5 => cell (v 0) (v 2)
  | 6 => cell (v 0) (v 3)
  | 7 => cell (v 1) (v 2)
  | 8 => cell (v 1) (v 3)
  | _ => cell (v 2) (v 3)

def permute4 (π : Equiv.Perm (Fin 4)) (u : Fin 10 → Bool) : Fin 10 → Bool :=
  readMask (fun i => u (colorSlot i)) (fun i j => u (pairSlot i j)) π

private def readOrder (u : Fin 10 → Bool) (a b c d : Fin 4) : Bool :=
  missing4 (u (colorSlot a)) (u (colorSlot b)) (u (colorSlot c)) (u (colorSlot d))
    (u (pairSlot a b)) (u (pairSlot a c)) (u (pairSlot a d))
    (u (pairSlot b c)) (u (pairSlot b d)) (u (pairSlot c d))

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem swap0 : ∀ a b c d ab ac ad bc bd cd : Bool,
    missing4 b a c d ab bc bd ac ad cd =
      missing4 a b c d ab ac ad bc bd cd := by decide +kernel

private theorem swap1 : ∀ a b c d ab ac ad bc bd cd : Bool,
    missing4 a c b d ac ab ad bc cd bd =
      missing4 a b c d ab ac ad bc bd cd := by decide +kernel

private theorem swap2 : ∀ a b c d ab ac ad bc bd cd : Bool,
    missing4 a b d c ab ad ac bd bc cd =
      missing4 a b c d ab ac ad bc bd cd := by decide +kernel

private theorem ord0 (u : Fin 10 → Bool) : readOrder u 0 1 2 3 = local4 u :=
  rfl

private theorem ord1 (u : Fin 10 → Bool) : readOrder u 1 0 2 3 = local4 u :=
  (swap0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9)).trans (ord0 u)

private theorem ord2 (u : Fin 10 → Bool) : readOrder u 0 2 1 3 = local4 u :=
  (swap1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9)).trans (ord0 u)

private theorem ord3 (u : Fin 10 → Bool) : readOrder u 0 1 3 2 = local4 u :=
  (swap2 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9)).trans (ord0 u)

private theorem ord4 (u : Fin 10 → Bool) : readOrder u 1 2 0 3 = local4 u :=
  (swap1 (u 1) (u 0) (u 2) (u 3) (u 4) (u 7) (u 8) (u 5) (u 6) (u 9)).trans (ord1 u)

private theorem ord5 (u : Fin 10 → Bool) : readOrder u 1 0 3 2 = local4 u :=
  (swap2 (u 1) (u 0) (u 2) (u 3) (u 4) (u 7) (u 8) (u 5) (u 6) (u 9)).trans (ord1 u)

private theorem ord6 (u : Fin 10 → Bool) : readOrder u 2 0 1 3 = local4 u :=
  (swap0 (u 0) (u 2) (u 1) (u 3) (u 5) (u 4) (u 6) (u 7) (u 9) (u 8)).trans (ord2 u)

private theorem ord7 (u : Fin 10 → Bool) : readOrder u 0 2 3 1 = local4 u :=
  (swap2 (u 0) (u 2) (u 1) (u 3) (u 5) (u 4) (u 6) (u 7) (u 9) (u 8)).trans (ord2 u)

private theorem ord8 (u : Fin 10 → Bool) : readOrder u 0 3 1 2 = local4 u :=
  (swap1 (u 0) (u 1) (u 3) (u 2) (u 4) (u 6) (u 5) (u 8) (u 7) (u 9)).trans (ord3 u)

private theorem ord9 (u : Fin 10 → Bool) : readOrder u 2 1 0 3 = local4 u :=
  (swap0 (u 1) (u 2) (u 0) (u 3) (u 7) (u 4) (u 8) (u 5) (u 9) (u 6)).trans (ord4 u)

private theorem ord10 (u : Fin 10 → Bool) : readOrder u 1 2 3 0 = local4 u :=
  (swap2 (u 1) (u 2) (u 0) (u 3) (u 7) (u 4) (u 8) (u 5) (u 9) (u 6)).trans (ord4 u)

private theorem ord11 (u : Fin 10 → Bool) : readOrder u 1 3 0 2 = local4 u :=
  (swap1 (u 1) (u 0) (u 3) (u 2) (u 4) (u 8) (u 7) (u 6) (u 5) (u 9)).trans (ord5 u)

private theorem ord12 (u : Fin 10 → Bool) : readOrder u 2 0 3 1 = local4 u :=
  (swap2 (u 2) (u 0) (u 1) (u 3) (u 5) (u 7) (u 9) (u 4) (u 6) (u 8)).trans (ord6 u)

private theorem ord13 (u : Fin 10 → Bool) : readOrder u 0 3 2 1 = local4 u :=
  (swap1 (u 0) (u 2) (u 3) (u 1) (u 5) (u 6) (u 4) (u 9) (u 7) (u 8)).trans (ord7 u)

private theorem ord14 (u : Fin 10 → Bool) : readOrder u 3 0 1 2 = local4 u :=
  (swap0 (u 0) (u 3) (u 1) (u 2) (u 6) (u 4) (u 5) (u 8) (u 9) (u 7)).trans (ord8 u)

private theorem ord15 (u : Fin 10 → Bool) : readOrder u 2 1 3 0 = local4 u :=
  (swap2 (u 2) (u 1) (u 0) (u 3) (u 7) (u 5) (u 9) (u 4) (u 8) (u 6)).trans (ord9 u)

private theorem ord16 (u : Fin 10 → Bool) : readOrder u 1 3 2 0 = local4 u :=
  (swap1 (u 1) (u 2) (u 3) (u 0) (u 7) (u 8) (u 4) (u 9) (u 5) (u 6)).trans (ord10 u)

private theorem ord17 (u : Fin 10 → Bool) : readOrder u 3 1 0 2 = local4 u :=
  (swap0 (u 1) (u 3) (u 0) (u 2) (u 8) (u 4) (u 7) (u 6) (u 9) (u 5)).trans (ord11 u)

private theorem ord18 (u : Fin 10 → Bool) : readOrder u 2 3 0 1 = local4 u :=
  (swap1 (u 2) (u 0) (u 3) (u 1) (u 5) (u 9) (u 7) (u 6) (u 4) (u 8)).trans (ord12 u)

private theorem ord19 (u : Fin 10 → Bool) : readOrder u 3 0 2 1 = local4 u :=
  (swap0 (u 0) (u 3) (u 2) (u 1) (u 6) (u 5) (u 4) (u 9) (u 8) (u 7)).trans (ord13 u)

private theorem ord20 (u : Fin 10 → Bool) : readOrder u 2 3 1 0 = local4 u :=
  (swap1 (u 2) (u 1) (u 3) (u 0) (u 7) (u 9) (u 5) (u 8) (u 4) (u 6)).trans (ord15 u)

private theorem ord21 (u : Fin 10 → Bool) : readOrder u 3 1 2 0 = local4 u :=
  (swap0 (u 1) (u 3) (u 2) (u 0) (u 8) (u 7) (u 4) (u 9) (u 6) (u 5)).trans (ord16 u)

private theorem ord22 (u : Fin 10 → Bool) : readOrder u 3 2 0 1 = local4 u :=
  (swap0 (u 2) (u 3) (u 0) (u 1) (u 9) (u 5) (u 7) (u 6) (u 8) (u 4)).trans (ord18 u)

private theorem ord23 (u : Fin 10 → Bool) : readOrder u 3 2 1 0 = local4 u :=
  (swap0 (u 2) (u 3) (u 1) (u 0) (u 9) (u 7) (u 5) (u 8) (u 6) (u 4)).trans (ord20 u)

private def orders : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(1,0,2,3),(0,2,1,3),(0,1,3,2),(1,2,0,3),(1,0,3,2),(2,0,1,3),(0,2,3,1),(0,3,1,2),(2,1,0,3),(1,2,3,0),(1,3,0,2),(2,0,3,1),(0,3,2,1),(3,0,1,2),(2,1,3,0),(1,3,2,0),(3,1,0,2),(2,3,0,1),(3,0,2,1),(2,3,1,0),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private theorem listed : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a,b,c,d) ∈ orders := by decide +kernel

private theorem all_orders (u : Fin 10 → Bool) :
    ∀ t ∈ orders, readOrder u t.1 t.2.1 t.2.2.1 t.2.2.2 = local4 u := by
  intro t ht
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ord0 u
  · exact ord1 u
  · exact ord2 u
  · exact ord3 u
  · exact ord4 u
  · exact ord5 u
  · exact ord6 u
  · exact ord7 u
  · exact ord8 u
  · exact ord9 u
  · exact ord10 u
  · exact ord11 u
  · exact ord12 u
  · exact ord13 u
  · exact ord14 u
  · exact ord15 u
  · exact ord16 u
  · exact ord17 u
  · exact ord18 u
  · exact ord19 u
  · exact ord20 u
  · exact ord21 u
  · exact ord22 u
  · exact ord23 u

theorem local4_perm (π : Equiv.Perm (Fin 4)) (u : Fin 10 → Bool) :
    local4 (permute4 π u) = local4 u := by
  have separate {i j : Fin 4} (h : i ≠ j) : π i ≠ π j := fun e => h (π.injective e)
  exact all_orders u _ (listed (π 0) (π 1) (π 2) (π 3)
    (separate (by decide)) (separate (by decide)) (separate (by decide)) (separate (by decide)) (separate (by decide)) (separate (by decide)))

private theorem four : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

theorem read_color {V : Type*} (χ : V → Bool) (cell : V → V → Bool) (v : Fin 4 → V) (i : Fin 4) :
    readMask χ cell v (colorSlot i) = χ (v i) := by
  rcases four i with rfl | rfl | rfl | rfl <;> rfl

theorem read_pair {V : Type*} (χ : V → Bool) (cell : V → V → Bool)
    (symm : ∀ x y, cell x y = cell y x) (v : Fin 4 → V) (i j : Fin 4) (h : i ≠ j) :
    readMask χ cell v (pairSlot i j) = cell (v i) (v j) := by
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    first | exact False.elim (h rfl) | rfl | exact symm _ _

private theorem ten : ∀ i : Fin 10, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by decide

/-- The Giraud predicate is independent of the order chosen for any four
vertices, provided that their pair labeling is symmetric. -/
theorem local4_reindex {V : Type*} (χ : V → Bool) (cell : V → V → Bool)
    (symm : ∀ x y, cell x y = cell y x) (v : Fin 4 → V) (π : Equiv.Perm (Fin 4)) :
    local4 (readMask χ cell (v ∘ π)) = local4 (readMask χ cell v) := by
  have same : readMask χ cell (v ∘ π) = permute4 π (readMask χ cell v) := by
    funext i
    rcases ten i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (read_color χ cell v (π 0)).symm
    · exact (read_color χ cell v (π 1)).symm
    · exact (read_color χ cell v (π 2)).symm
    · exact (read_color χ cell v (π 3)).symm
    · exact (read_pair χ cell symm v (π 0) (π 1) (fun e => (by decide : (0 : Fin 4) ≠ 1) (π.injective e))).symm
    · exact (read_pair χ cell symm v (π 0) (π 2) (fun e => (by decide : (0 : Fin 4) ≠ 2) (π.injective e))).symm
    · exact (read_pair χ cell symm v (π 0) (π 3) (fun e => (by decide : (0 : Fin 4) ≠ 3) (π.injective e))).symm
    · exact (read_pair χ cell symm v (π 1) (π 2) (fun e => (by decide : (1 : Fin 4) ≠ 2) (π.injective e))).symm
    · exact (read_pair χ cell symm v (π 1) (π 3) (fun e => (by decide : (1 : Fin 4) ≠ 3) (π.injective e))).symm
    · exact (read_pair χ cell symm v (π 2) (π 3) (fun e => (by decide : (2 : Fin 4) ≠ 3) (π.injective e))).symm
  rw [same,local4_perm]

/-- Evaluate four labeled vertices in their original order. -/
def evalQuad (c : Fin 4 → Bool) (z : Fin 4 → Fin 4 → Bool) : Bool :=
  local4 (readMask c z id)

theorem evalQuad_perm (p : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) (z : Fin 4 → Fin 4 → Bool)
    (symm : ∀ i j, z i j = z j i) :
    evalQuad (c ∘ p) (fun i j => z (p i) (p j)) = evalQuad c z :=
  local4_reindex c z symm id p

end FleetHelpers.GiraudLocal
