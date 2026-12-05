prelude
import CollisionBoundary

namespace A154258.CollisionMultiplicity

open A154258.CollisionFacts A154258.CollisionClassification A154258.CollisionBoundary

def edge (s t b u : Nat) : Prop := goodSmall s t b u ∨ goodLarge s t b u

def partners (s t b u : Nat) : Prop := edge s t b u ∨ edge b u s t

private theorem edge_gt {s t b u : Nat} (h : edge s t b u) : u<t := by
  rcases h with h | h
  · unfold goodSmall at h
    omega
  · unfold goodLarge at h
    omega

theorem unordered {s t b u : Nat} (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (ne : s≠b ∨ t≠u) :
    (shift s t=shift b u ∧ admissible s t ∧ admissible b u) ↔ partners s t b u := by
  constructor
  · rintro ⟨he,ha,ha'⟩
    by_cases h : u<t
    · exact Or.inl ((admissible_oriented hs hu h).1 ⟨he,ha,ha'⟩)
    · have v : t<u := by
        by_cases e : t=u
        · subst u
          have fs : fib s=fib b := Nat.add_right_cancel he
          have := index_eq hs hb fs
          omega
        · omega
      exact Or.inr ((admissible_oriented hb ht v).1 ⟨he.symm,ha',ha⟩)
  · rintro (h|h)
    · exact (admissible_oriented hs hu (edge_gt h)).2 h
    · obtain ⟨he,ha,ha'⟩ := (admissible_oriented hb ht (edge_gt h)).2 h
      exact ⟨he.symm,ha',ha⟩

def boundaryPartner (s t : Nat) : Nat × Nat :=
  match s,t with
  | 5,3 => (6,2)
  | 5,4 => (7,2)
  | 7,4 => (8,2)
  | 6,4 => (7,3)
  | 9,5 => (10,3)
  | 5,5 => (8,4)
  | 6,2 => (5,3)
  | 7,2 => (5,4)
  | 8,2 => (7,4)
  | 7,3 => (6,4)
  | 10,3 => (9,5)
  | 8,4 => (5,5)
  | _,_ => (0,0)

/-- Computes the unique possible partner from an endpoint of an admissible edge. -/
def partner (s t : Nat) : Nat × Nat :=
  if 6≤t ∧ s+1=2*t then (2*t,t-2)
  else if 6≤t ∧ s+3=2*t then (2*t-1,t-2)
  else if 4≤t ∧ s=2*t+4 then (2*t+3,t+2)
  else if 4≤t ∧ s=2*t+3 then (2*t+1,t+2)
  else boundaryPartner s t

private theorem pair_eq {a b c d : Nat} (h : a=c) (k : b=d) : (a,b)=(c,d) := by
  cases h
  cases k
  rfl

theorem computed_partner {s t b u : Nat} (h : partners s t b u) : partner s t=(b,u) := by
  rcases h with (p|p)|(p|p)
  · rcases p with p|p|p|p|p|p
    all_goals rcases p with ⟨rfl,rfl,rfl,rfl⟩ <;> decide
  · rcases p with ⟨lo,rt,⟨x,y⟩|⟨x,y,z⟩⟩
    · have cond : 6≤t ∧ s+1=2*t := ⟨lo,x⟩
      simp only [partner,if_pos cond]
      exact pair_eq (by omega) (by omega)
    · have nex : ¬(6≤t ∧ s+1=2*t) := by omega
      have cond : 6≤t ∧ s+3=2*t := ⟨lo,x⟩
      simp only [partner,if_neg nex,if_pos cond]
      exact pair_eq (by omega) (by omega)
  · rcases p with p|p|p|p|p|p
    all_goals rcases p with ⟨rfl,rfl,rfl,rfl⟩ <;> decide
  · rcases p with ⟨lo,rt,⟨x,y⟩|⟨x,y,z⟩⟩
    · have a : ¬(6≤t ∧ s+1=2*t) := by omega
      have b' : ¬(6≤t ∧ s+3=2*t) := by omega
      have c : 4≤t ∧ s=2*t+4 := by omega
      simp only [partner,if_neg a,if_neg b',if_pos c]
      exact pair_eq (by omega) (by omega)
    · have a : ¬(6≤t ∧ s+1=2*t) := by omega
      have b' : ¬(6≤t ∧ s+3=2*t) := by omega
      have c : ¬(4≤t ∧ s=2*t+4) := by omega
      have d : 4≤t ∧ s=2*t+3 := by omega
      simp only [partner,if_neg a,if_neg b',if_neg c,if_pos d]
      exact pair_eq (by omega) (by omega)

theorem unique_partner {s t b u c v : Nat} (p : partners s t b u) (q : partners s t c v) :
    b=c ∧ u=v := by
  have e : (b,u)=(c,v) := (computed_partner p).symm.trans (computed_partner q)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem at_most_two {s t b u c v : Nat} (hs : 2≤s) (ht : 2≤t)
    (hb : 2≤b) (hu : 2≤u) (hc : 2≤c) (hv : 2≤v)
    (ne₁ : s≠b ∨ t≠u) (ne₂ : s≠c ∨ t≠v)
    (first : shift s t=shift b u) (second : shift s t=shift c v)
    (a : admissible s t) (d : admissible b u) (e : admissible c v) : b=c ∧ u=v :=
  unique_partner ((unordered hs ht hb hu ne₁).1 ⟨first,a,d⟩)
    ((unordered hs ht hc hv ne₂).1 ⟨second,a,e⟩)

#print axioms unordered
#print axioms at_most_two
end A154258.CollisionMultiplicity
