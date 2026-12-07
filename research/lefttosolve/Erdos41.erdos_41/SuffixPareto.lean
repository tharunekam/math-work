module
prelude
public import PrefixTransplant
public import Init.Data.List.Pairwise
public import Init.ByCases

@[expose] public section
namespace Erdos41.SuffixPareto

/-- Both the suffix and the fixed row are recorded with their largest site
first, so a new last site is a list cons. -/
def Valid (base s : List Nat) : Prop :=
  (s++base).Pairwise (· > ·) ∧ PrefixTransplant.B3 (fun z => z∈s++base)

def Below : List Nat → List Nat → Prop
  | [],[] => True
  | a::s,b::t => a≤b ∧ Below s t
  | _,_ => False

theorem refl (s : List Nat) : Below s s := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨Nat.le_refl a,ih⟩

theorem tail {base s : List Nat} {x : Nat} (h : Valid base (x::s)) : Valid base s := by
  have ord : (x::(s++base)).Pairwise (· > ·) := h.1
  refine ⟨(List.pairwise_cons.mp ord).2,?_⟩
  intro u v hu hv lu lv eq
  exact h.2 u v (fun z hz => List.mem_cons_of_mem x (hu z hz))
    (fun z hz => List.mem_cons_of_mem x (hv z hz)) lu lv eq

def Minimal (base s : List Nat) : Prop :=
  Valid base s ∧ ∀ t,Valid base t → Below t s → t=s

def First (base s : List Nat) (x : Nat) : Prop :=
  Valid base (x::s) ∧ ∀ y,Valid base (y::s) → x≤y

/-- Each old minimal suffix has exactly one minimal child, namely the least
legal next site. Other new minimal suffixes have dominated parent prefixes. -/
theorem minimal_child_iff {base s : List Nat} (h : Minimal base s) (x : Nat) :
    Minimal base (x::s) ↔ First base s x := by
  constructor
  · intro m
    refine ⟨m.1,?_⟩
    intro y good
    by_cases le : x≤y
    · exact le
    · have eq := m.2 (y::s) good (show Below (y::s) (x::s) from ⟨by omega,refl s⟩)
      have same := (List.cons.inj eq).1
      omega
  · intro least
    refine ⟨least.1,?_⟩
    intro t ht le
    cases t with
    | nil => exact False.elim le
    | cons y t =>
      obtain ⟨yx,ts⟩ := le
      have eq := h.2 t (tail ht) ts
      subst t
      have xy := least.2 y ht
      have same : y=x := by omega
      rw [same]

/-- Given a complete k-site frontier and one actual extension of each face,
the largest displayed extra site bounds every minimal (k+1)-site suffix. -/
theorem successor_ceiling {base : List Nat} (faces : List (List Nat)) (next : List Nat → Nat)
    (k M : Nat) (cover : ∀ s,Valid base s → s.length=k → ∃ p∈faces,Below p s)
    (extendFace : ∀ p∈faces,Valid base (next p::p)) (bound : ∀ p∈faces,next p≤M)
    (s : List Nat) (n : s.length=k) (x : Nat) (m : Minimal base (x::s)) : x≤M := by
  obtain ⟨p,hp,ps⟩ := cover s (tail m.1) n
  have hM := bound p hp
  by_cases small : x≤M
  · exact small
  · have eq := m.2 (next p::p) (extendFace p hp)
        (show Below (next p::p) (x::s) from ⟨by omega,ps⟩)
    have same := (List.cons.inj eq).1
    omega

end Erdos41.SuffixPareto
#print axioms Erdos41.SuffixPareto.minimal_child_iff
#print axioms Erdos41.SuffixPareto.successor_ceiling
