import Init

/-! Finite certificates eliminating sparse colorings of an interval of length 102. -/

namespace Green17Lower102

structure Model where
  red : Nat → Bool
  free : ∀ a d, 0 < d → a+2*d < 102 →
    red a = true → red (a+d) = true → red (a+2*d) = true → False
  hit : ∀ a d, 0 < d → a+16*d < 102 → ∃ t : Nat, t < 17 ∧ red (a+t*d) = true
  cap : ∀ xs : List Nat, xs.Nodup → (∀ j ∈ xs, j < 102 ∧ red j = true) → xs.length ≤ 7

def Sparse (m : Model) (seeds : List Nat) : Prop :=
  ∀ j, j < 51 → m.red j = true → j ∈ seeds

def Selected (m : Model) (rs : List Nat) : Prop :=
  ∀ j ∈ rs, j < 102 ∧ m.red j = true

def Denied (seeds rs : List Nat) : Prop :=
  ∀ m : Model, Sparse m seeds → Selected m rs → False

def middle (x y z : Nat) : Bool := decide (x < y ∧ x+z=2*y)
def clashes (rs : List Nat) (j : Nat) : Bool :=
  rs.any fun x => rs.any fun y => middle x y j || middle j x y || middle x j y

theorem not_middle (m : Model) {x y z : Nat}
    (xr : m.red x = true) (yr : m.red y = true) (zr : m.red z = true) (zw : z < 102) :
    middle x y z = false := by
  unfold middle
  simp only [decide_eq_false_iff_not]
  rintro ⟨xy,e⟩
  have b : x+(y-x) = y := by omega
  have c : x+2*(y-x) = z := by omega
  exact m.free x (y-x) (by omega) (by omega) xr (by rwa [b]) (by rwa [c])

private theorem not_clashes (m : Model) (rs : List Nat) (h : Selected m rs)
    (j : Nat) (jw : j < 102) (jr : m.red j = true) : clashes rs j = false := by
  unfold clashes
  apply List.any_eq_false.mpr
  intro x hx bad
  obtain ⟨y,hy,bad⟩ := List.any_eq_true.mp bad
  have ⟨xw,xr⟩ := h x hx
  have ⟨yw,yr⟩ := h y hy
  rw [not_middle m xr yr jr jw,not_middle m jr xr yr yw,not_middle m xr jr yr yw] at bad
  contradiction

def row (a d : Nat) : List Nat := (List.range 17).map (fun t => a+t*d)

def possibilities (seeds rs : List Nat) (a d : Nat) : List Nat :=
  (row a d).filter (fun j => (decide (51 ≤ j) || seeds.contains j) && !(clashes rs j))

theorem exists_allowed (seeds rs : List Nat) (a d : Nat) (dp : 0 < d)
    (limit : a+16*d < 102) (m : Model) (s : Sparse m seeds) (h : Selected m rs) :
    ∃ j ∈ possibilities seeds rs a d, j < 102 ∧ m.red j = true := by
  obtain ⟨t,tt,r⟩ := m.hit a d dp limit
  let j := a+t*d
  have mul := Nat.mul_le_mul_right d (show t ≤ 16 by omega)
  have bound : j < 102 := by dsimp [j];omega
  refine ⟨j,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t,List.mem_range.mpr tt,rfl⟩,?_⟩,bound,r⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,by simp [not_clashes m rs h j bound r]⟩
  by_cases inside : j < 51
  · rw [Bool.or_eq_true]
    exact Or.inr (List.contains_iff_mem.mpr (s j inside r))
  · simp [show 51 ≤ j by omega]

inductive All (P : Nat → Prop) : List Nat → Prop
  | nil : All P []
  | cons {j js} : P j → All P js → All P (j::js)

theorem All.use {P : Nat → Prop} {js : List Nat} (all : All P js) (j : Nat) (hj : j ∈ js) : P j := by
  induction all with
  | nil => simp at hj
  | @cons a tail ha hs ih =>
    rcases List.mem_cons.mp hj with eq | rest
    · exact eq ▸ ha
    · exact ih rest

theorem split (seeds rs : List Nat) (a d : Nat) (opts : List Nat)
    (dp : 0 < d) (limit : a+16*d < 102) (choices : possibilities seeds rs a d = opts)
    (children : All (fun j => Denied seeds (j::rs)) opts) : Denied seeds rs := by
  intro m s h
  obtain ⟨j,mem,w,r⟩ := exists_allowed seeds rs a d dp limit m s h
  rw [choices] at mem
  apply children.use j mem m s
  intro v hv
  rcases List.mem_cons.mp hv with eq | old
  · exact eq ▸ ⟨w,r⟩
  · exact h v old

theorem full (seeds rs : List Nat) (a d : Nat) (dp : 0 < d) (limit : a+16*d < 102)
    (len : rs.length=7) (nd : rs.Nodup)
    (disjoint : (row a d).all (fun j => !(rs.contains j)) = true) : Denied seeds rs := by
  intro m _ h
  obtain ⟨t,tt,r⟩ := m.hit a d dp limit
  let j := a+t*d
  have mul := Nat.mul_le_mul_right d (show t ≤ 16 by omega)
  have bound : j < 102 := by dsimp [j];omega
  have onrow : j ∈ row a d := List.mem_map.mpr ⟨t,List.mem_range.mpr tt,rfl⟩
  have fresh := List.all_eq_true.mp disjoint j onrow
  have distinct : j ∉ rs := by simpa using fresh
  have cap := m.cap (j::rs) (List.nodup_cons.mpr ⟨distinct,nd⟩) (by
    intro v hv
    rcases List.mem_cons.mp hv with eq | old
    · exact eq ▸ ⟨bound,r⟩
    · exact h v old)
  simp [len] at cap

end Green17Lower102
