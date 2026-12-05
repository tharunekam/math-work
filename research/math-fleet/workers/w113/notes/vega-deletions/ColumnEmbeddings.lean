import Init

namespace VegaColumns

inductive Row where
  | first | second | third
deriving DecidableEq

structure Position (d : Nat) where
  row : Row
  col : Fin d
  present : row = .third → col.val + 1 < d

def number {d : Nat} (p : Position d) : Nat :=
  match p.row with
  | .first => p.col.val
  | .second => d + p.col.val
  | .third => 2*d + p.col.val

private theorem bounded {d : Nat} (hd : 2 ≤ d) (p : Position d) :
    number p < 3*d-1 := by
  rcases p with ⟨r,c,hc⟩
  have bound := c.isLt
  cases r with
  | first => change c.val < 3*d-1; omega
  | second => change d+c.val < 3*d-1; omega
  | third =>
    have endpos := hc rfl
    change 2*d+c.val < 3*d-1
    omega

def inner {d : Nat} (hd : 2 ≤ d) (p : Position d) : Fin (3*d-1) :=
  ⟨number p, bounded hd p⟩

def coordinates {d : Nat} (p : Fin (3*d-1)) : Position d :=
  if a : p.val < d then ⟨.first, ⟨p.val,a⟩, by simp⟩
  else if b : p.val < 2*d then ⟨.second, ⟨p.val-d,by omega⟩, by simp⟩
  else ⟨.third, ⟨p.val-2*d, by omega⟩, by
    intro _
    change p.val-2*d+1 < d
    have bound := p.isLt
    omega⟩

private theorem coordinates_number {d : Nat} (p : Fin (3*d-1)) :
    number (coordinates p) = p.val := by
  unfold coordinates
  split <;> first | rfl | skip
  split <;> simp only [number] <;> omega

private theorem number_injective {d : Nat} (p q : Position d)
    (h : number p = number q) : p = q := by
  rcases p with ⟨r,c,hc⟩
  rcases q with ⟨s,e,he⟩
  cases r <;> cases s <;> simp only [number] at h <;>
    first | (have eq : c=e := Fin.ext (by omega); subst e; rfl) | omega

abbrev Increasing {k d : Nat} (f : Fin k → Fin d) :=
  ∀ a b : Fin k, a.val < b.val → (f a).val < (f b).val

def liftPosition {k d : Nat} (hk : 2 ≤ k) (f : Fin k → Fin d)
    (hf : Increasing f) (p : Position k) : Position d :=
  ⟨p.row, f p.col, by
    intro hr
    let last : Fin k := ⟨k-1,by omega⟩
    have h : p.col.val < last.val := by
      have := p.present hr
      dsimp [last]; omega
    have step := hf p.col last h
    have bound := (f last).isLt
    omega⟩

private theorem lift_injective {k d : Nat} (hk : 2 ≤ k) (f : Fin k → Fin d)
    (hf : Increasing f) (p q : Position k) (e : liftPosition hk f hf p = liftPosition hk f hf q) : p=q := by
  have hr := congrArg Position.row e
  have hc := congrArg Position.col e
  rcases p with ⟨r,c,hc'⟩
  rcases q with ⟨s,j,hj'⟩
  change r = s at hr
  change f c = f j at hc
  have eq : c=j := by
    apply Fin.ext
    have h1 := hf c j
    have h2 := hf j c
    rw [hc] at h1 h2
    omega
  subst j; subst s; rfl

abbrev Vertex (d : Nat) := Fin (3*d-1) ⊕ Fin 8

def embed {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d) (f : Fin k → Fin d)
    (hf : Increasing f) : Vertex k → Vertex d
  | .inl p => .inl (inner hd (liftPosition hk f hf (coordinates p)))
  | .inr t => .inr t

theorem embed_injective {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d) (f : Fin k → Fin d)
    (hf : Increasing f) (x y : Vertex k) (h : embed hk hd f hf x = embed hk hd f hf y) : x=y := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      have equal := congrArg Fin.val (Sum.inl.inj h)
      have coords := lift_injective hk f hf _ _ (number_injective _ _ equal)
      have value := congrArg number coords
      simp only [coordinates_number] at value
      exact congrArg Sum.inl (Fin.ext value)
    | inr t => cases h
  | inr t =>
    cases y with
    | inl p => cases h
    | inr u => exact congrArg Sum.inr (Sum.inr.inj h)

def coreEdge (d p q : Nat) : Prop :=
  d ≤ (q+(3*d-1)-p)%(3*d-1) ∧ (q+(3*d-1)-p)%(3*d-1) ≤ 2*d-1

private theorem interval {d p q : Nat} (hd : 2 ≤ d) (hp : p < 3*d-1) (hq : q < 3*d-1) :
    coreEdge d p q ↔ (d ≤ q-p ∧ q-p ≤ 2*d-1) ∨ (d ≤ p-q ∧ p-q ≤ 2*d-1) := by
  unfold coreEdge
  by_cases h : p ≤ q
  · have e : q+(3*d-1)-p = (q-p)+(3*d-1) := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q-p < 3*d-1)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : q+(3*d-1)-p < 3*d-1)]
    omega

def rowEdge (r s : Row) (a b : Nat) : Prop :=
  match r,s with
  | .first,.second | .second,.third => a ≤ b
  | .second,.first | .third,.second => b ≤ a
  | .first,.third => b < a
  | .third,.first => a < b
  | _,_ => False

theorem core_row_rule {d : Nat} (hd : 2 ≤ d) (p q : Position d) :
    coreEdge d (number p) (number q) ↔ rowEdge p.row q.row p.col.val q.col.val := by
  rw [interval hd (bounded hd p) (bounded hd q)]
  rcases p with ⟨r,a,ha⟩
  rcases q with ⟨s,b,hb⟩
  cases r <;> cases s <;> simp [number,rowEdge] <;> omega

private theorem compare_lt {k d : Nat} (f : Fin k → Fin d) (hf : Increasing f) (a b : Fin k) :
    (f a).val < (f b).val ↔ a.val < b.val := by
  constructor
  · intro h
    by_cases e : a.val = b.val
    · have eq : a=b := Fin.ext e
      subst b; omega
    · have opposite := hf b a
      omega
  · exact hf a b

private theorem compare_le {k d : Nat} (f : Fin k → Fin d) (hf : Increasing f) (a b : Fin k) :
    (f a).val ≤ (f b).val ↔ a.val ≤ b.val := by
  have := compare_lt f hf b a
  omega

private theorem row_lift {k d : Nat} (hk : 2 ≤ k) (f : Fin k → Fin d) (hf : Increasing f)
    (p q : Position k) :
    rowEdge (liftPosition hk f hf p).row (liftPosition hk f hf q).row
        (liftPosition hk f hf p).col.val (liftPosition hk f hf q).col.val ↔
      rowEdge p.row q.row p.col.val q.col.val := by
  rcases p with ⟨r,a,ha⟩
  rcases q with ⟨s,b,hb⟩
  cases r <;> cases s <;> first | exact Iff.rfl | exact compare_lt f hf _ _ | exact compare_le f hf _ _

def cross (d p t : Nat) : Prop :=
  ((t=0 ∨ t=3) ∧ p<d) ∨ ((t=4 ∨ t=1) ∧ d≤p ∧ p<2*d) ∨ ((t=2 ∨ t=5) ∧ 2*d≤p)

def exterior (a b : Nat) : Prop :=
  (a < 6 ∧ b < 6 ∧ ((a+1)%6=b ∨ (b+1)%6=a)) ∨
  (a=6 ∧ (b=0 ∨ b=4 ∨ b=2 ∨ b=7)) ∨ (b=6 ∧ (a=0 ∨ a=4 ∨ a=2 ∨ a=7)) ∨
  (a=7 ∧ (b=3 ∨ b=1 ∨ b=5 ∨ b=6)) ∨ (b=7 ∧ (a=3 ∨ a=1 ∨ a=5 ∨ a=6))

def adj (d : Nat) : Vertex d → Vertex d → Prop
  | .inl p,.inl q => coreEdge d p.val q.val
  | .inl p,.inr t | .inr t,.inl p => cross d p.val t.val
  | .inr a,.inr b => exterior a.val b.val

private def rowCross (r : Row) (t : Nat) : Prop :=
  match r with
  | .first => t=0 ∨ t=3
  | .second => t=4 ∨ t=1
  | .third => t=2 ∨ t=5

private theorem cross_row_rule {d : Nat} (p : Position d) (t : Nat) :
    cross d (number p) t ↔ rowCross p.row t := by
  rcases p with ⟨r,c,hc⟩
  cases r <;> simp [cross,rowCross,number] <;> omega

theorem induced_columns {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (f : Fin k → Fin d) (hf : Increasing f) (x y : Vertex k) :
    adj d (embed hk hd f hf x) (embed hk hd f hf y) ↔ adj k x y := by
  have mixed (p : Fin (3*k-1)) (t : Fin 8) :
      cross d (number (liftPosition hk f hf (coordinates p))) t.val ↔ cross k p.val t.val := by
    rw [cross_row_rule, ← coordinates_number p, cross_row_rule]
    rfl
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      change coreEdge d (number _) (number _) ↔ coreEdge k p.val q.val
      rw [core_row_rule hd, ← coordinates_number p, ← coordinates_number q, core_row_rule hk]
      exact row_lift hk f hf _ _
    | inr t => exact mixed p t
  | inr t =>
    cases y with
    | inl p => exact mixed p t
    | inr u => rfl

-- This displayed predicate is copied from the registered `vega_adj_symm` edge hypothesis.
def registeredAdj (i : Nat) (x y : Vertex i) : Prop :=
  match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

theorem registered_agreement (d : Nat) (x y : Vertex d) : registeredAdj d x y ↔ adj d x y := by
  cases x <;> cases y <;> rfl

theorem registered_induced {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d) (f : Fin k → Fin d)
    (hf : Increasing f) (x y : Vertex k) :
    registeredAdj d (embed hk hd f hf x) (embed hk hd f hf y) ↔ registeredAdj k x y :=
  (registered_agreement _ _ _).trans ((induced_columns hk hd f hf x y).trans (registered_agreement _ _ _).symm)

theorem embed_column {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d) (f : Fin k → Fin d)
    (hf : Increasing f) (p : Position k) :
    embed hk hd f hf (.inl (inner hk p)) = .inl (inner hd (liftPosition hk f hf p)) := by
  have e : coordinates (inner hk p) = p :=
    number_injective _ _ (coordinates_number (inner hk p))
  simp only [embed, e]

theorem embed_exterior {k d : Nat} (hk : 2 ≤ k) (hd : 2 ≤ d) (f : Fin k → Fin d)
    (hf : Increasing f) (t : Fin 8) : embed hk hd f hf (.inr t) = .inr t := rfl

def kept (d : Nat) : Vertex d → Prop
  | .inl p => p.val < 2*d
  | .inr _ => True

def outerColor (t : Fin 8) : Fin 3 := #[1,0,1,2,0,2,2,1][t.val]!

def color (d : Nat) : Vertex d → Fin 3
  | .inl p => if p.val < d then 0 else 1
  | .inr t => outerColor t

private instance (a b : Nat) : Decidable (exterior a b) := by unfold exterior; infer_instance

private theorem outerColor_proper :
    ∀ a b : Fin 8, exterior a.val b.val → outerColor a ≠ outerColor b := by decide

private theorem first_color :
    ∀ t : Fin 8, (t.val=0 ∨ t.val=3) → (0 : Fin 3) ≠ outerColor t := by decide

private theorem second_color :
    ∀ t : Fin 8, (t.val=4 ∨ t.val=1) → (1 : Fin 3) ≠ outerColor t := by decide

theorem proper_after_third_row_deletion (d : Nat) (hd : 2 ≤ d) (x y : Vertex d)
    (hx : kept d x) (hy : kept d y) (edge : registeredAdj d x y) : color d x ≠ color d y := by
  have h := (registered_agreement d x y).mp edge
  have mixed (p : Fin (3*d-1)) (t : Fin 8) (hp : p.val < 2*d) (e : cross d p.val t.val) :
      color d (.inl p) ≠ outerColor t := by
    change (if p.val < d then (0 : Fin 3) else 1) ≠ outerColor t
    unfold cross at e
    split
    · apply first_color; omega
    · apply second_color; omega
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      change p.val < 2*d at hx
      change q.val < 2*d at hy
      have dist := (interval hd p.isLt q.isLt).mp h
      simp only [color]
      split <;> split <;> first | decide | omega
    | inr b => exact mixed p b hx h
  | inr a =>
    cases y with
    | inl q => exact Ne.symm (mixed q a hy h)
    | inr b => exact outerColor_proper a b h

def deletedAt {d : Nat} (j : Fin (d-1)) : Vertex d :=
  .inl ⟨2*d+j.val,by omega⟩

theorem deletedAt_removed {d : Nat} (j : Fin (d-1)) : ¬ kept d (deletedAt j) := by
  change ¬ 2*d+j.val < 2*d
  omega

theorem deletedAt_injective {d : Nat} (j k : Fin (d-1)) (h : deletedAt j=deletedAt k) : j=k := by
  have eq := congrArg Fin.val (Sum.inl.inj h)
  change 2*d+j.val=2*d+k.val at eq
  apply Fin.ext
  omega

theorem deleted_exactly {d : Nat} (hd : 2 ≤ d) (x : Vertex d) :
    ¬ kept d x ↔ ∃ j : Fin (d-1), deletedAt j=x ∧ ∀ k : Fin (d-1), deletedAt k=x → k=j := by
  cases x with
  | inl p =>
    change (¬p.val < 2*d) ↔ _
    constructor
    · intro hp
      let j : Fin (d-1) := ⟨p.val-2*d,by omega⟩
      refine ⟨j, ?_, ?_⟩
      · apply congrArg Sum.inl
        apply Fin.ext
        change 2*d+(p.val-2*d)=p.val
        omega
      · intro k hk
        have eq := congrArg Fin.val (Sum.inl.inj hk)
        change 2*d+k.val=p.val at eq
        apply Fin.ext
        dsimp [j]; omega
    · rintro ⟨j,e,_⟩
      have eq := congrArg Fin.val (Sum.inl.inj e)
      change 2*d+j.val=p.val at eq
      omega
  | inr t =>
    constructor
    · intro h; exact False.elim (h trivial)
    · rintro ⟨j,h,_⟩; cases h

end VegaColumns
#print axioms VegaColumns.core_row_rule
#print axioms VegaColumns.embed_injective
#print axioms VegaColumns.induced_columns
#print axioms VegaColumns.registered_induced
#print axioms VegaColumns.embed_column
#print axioms VegaColumns.proper_after_third_row_deletion
#print axioms VegaColumns.embed_exterior
#print axioms VegaColumns.deletedAt_removed
#print axioms VegaColumns.deletedAt_injective
#print axioms VegaColumns.deleted_exactly
