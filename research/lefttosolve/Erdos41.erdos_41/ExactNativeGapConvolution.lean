module
prelude
public import ListTripleBridge
public import Init.ByCases
public import Init.Data.List.Pairwise
public import Init.Data.List.Count

@[expose] public section
namespace Erdos41.ExactNativeGapConvolution

abbrev Record := Nat × Nat × Nat × Nat

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a,b,c], P x := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> assumption

/-- An ordered sum of two proper directed gaps at the old displacement p−q
is a path from q to p, in one of the two orders. -/
theorem path_cases {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d p q : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hp : P p) (hq : P q)
    (hab : a ≠ b) (hcd : c ≠ d) (hpq : p ≠ q) (e : a+c+q=b+d+p) :
    (a=d ∧ b=q ∧ c=p) ∨ (a=p ∧ c=b ∧ d=q) := by
  have perm := hP [a,c,q] [b,d,p] (support ha hc hq) (support hb hd hp) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have h₁ := perm.mem_iff.mp (show a∈[a,c,q] from .head _)
  have h₂ := perm.mem_iff.mp (show c∈[a,c,q] from .tail _ (.head _))
  have h₄ := perm.mem_iff.mpr (show d∈[b,d,p] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h₁ h₂ h₄
  by_cases had : a=d
  · left
    rcases h₂ with hcb|hcd'|hcp
    · omega
    · exact (hcd hcd').elim
    · exact ⟨had,by omega,hcp⟩
  · right
    have hap : a=p := h₁.resolve_left hab |>.resolve_left had
    have hdq : d=q := h₄.resolve_left (Ne.symm had) |>.resolve_left (Ne.symm hcd)
    exact ⟨hap,by omega,hdq⟩

def Hit (F : List Nat) (p q : Nat) : Record → Prop
  | (a,b,c,d) => a∈F ∧ b∈F ∧ c∈F ∧ d∈F ∧ a≠b ∧ c≠d ∧ a+c+q=b+d+p

def centers (F : List Nat) (p q : Nat) : List Nat :=
  F.filter (fun z => decide (z ≠ p ∧ z ≠ q))

def first (p q z : Nat) : Record := (z,q,p,z)
def second (p q z : Nat) : Record := (p,z,z,q)

def enumerate (F : List Nat) (p q : Nat) : List Record :=
  if p∈F ∧ q∈F then (centers F p q).map (first p q) ++ (centers F p q).map (second p q)
  else []

private theorem mem_centers {F : List Nat} {p q z : Nat} :
    z∈centers F p q ↔ z∈F ∧ z≠p ∧ z≠q := by simp [centers]

/-- The explicit convolution records are exactly all genuine four-endpoint
solutions, including the empty case when a native endpoint is external. -/
theorem mem_enumerate {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {F : List Nat} (inside : ∀ x∈F, P x) {p q : Nat} (hp : P p) (hq : P q)
    (hpq : p≠q) (r : Record) : r∈enumerate F p q ↔ Hit F p q r := by
  rcases r with ⟨a,b,c,d⟩
  change _ ↔ a∈F ∧ b∈F ∧ c∈F ∧ d∈F ∧ a≠b ∧ c≠d ∧ a+c+q=b+d+p
  constructor
  · intro hr
    unfold enumerate at hr
    split at hr
    next sites =>
      simp only [List.mem_append,List.mem_map] at hr
      rcases sites with ⟨hpF,hqF⟩
      rcases hr with ⟨z,hz,eq⟩|⟨z,hz,eq⟩
      · rcases mem_centers.mp hz with ⟨hzF,hzp,hzq⟩
        cases eq
        exact ⟨hzF,hqF,hpF,hzF,hzq,Ne.symm hzp,by omega⟩
      · rcases mem_centers.mp hz with ⟨hzF,hzp,hzq⟩
        cases eq
        exact ⟨hpF,hzF,hzF,hqF,Ne.symm hzp,hzq,by omega⟩
    next => simp at hr
  · rintro ⟨ha,hb,hc,hd,hab,hcd,e⟩
    rcases path_cases hP (inside _ ha) (inside _ hb) (inside _ hc) (inside _ hd) hp hq hab hcd hpq e with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · simp only [enumerate,if_pos (And.intro hc hb),List.mem_append,List.mem_map]
      exact Or.inl ⟨a,mem_centers.mpr ⟨ha,Ne.symm hcd,hab⟩,rfl⟩
    · simp only [enumerate,if_pos (And.intro ha hd),List.mem_append,List.mem_map]
      exact Or.inr ⟨c,mem_centers.mpr ⟨hc,Ne.symm hab,hcd⟩,rfl⟩

theorem enumerate_length (F : List Nat) (p q : Nat) :
    (enumerate F p q).length = if p∈F ∧ q∈F then 2*(centers F p q).length else 0 := by
  unfold enumerate
  split <;> simp [Nat.two_mul]

/-- Distinct sites produce distinct ordered records; exchanging the two
gaps cannot duplicate a record because its center differs from p. -/
theorem enumerate_nodup {F : List Nat} (hn : F.Nodup) (p q : Nat) :
    (enumerate F p q).Nodup := by
  have clean : (centers F p q).Nodup := List.filter_sublist.nodup hn
  unfold enumerate
  split
  · apply List.nodup_append.mpr
    constructor
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ clean
      intro u v _ _ h eq
      exact h (congrArg Prod.fst eq)
    · constructor
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ clean
        intro u v _ _ h eq
        exact h (congrArg (fun x : Record => x.2.1) eq)
      · intro a ha b hb eq
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
        exact (mem_centers.mp hu).2.1 (congrArg Prod.fst eq)
  · exact List.nodup_nil

private theorem split_length (F : List Nat) (p q : Nat) (hpq : p≠q) :
    (centers F p q).length + F.count p + F.count q = F.length := by
  induction F with
  | nil => simp [centers]
  | cons z F ih =>
    by_cases zp : z=p <;> by_cases zq : z=q <;>
      simp_all [centers] <;> omega

/-- Exact coefficient at every full native displacement. The value is zero
whenever either endpoint is absent from the finite list of sites. -/
theorem exact_length {F : List Nat} (hn : F.Nodup) {p q : Nat} (hpq : p≠q) :
    (enumerate F p q).length = if p∈F ∧ q∈F then 2*(F.length-2) else 0 := by
  rw [enumerate_length]
  split
  next sites =>
    have h := split_length F p q hpq
    rw [hn.count,hn.count,if_pos sites.1,if_pos sites.2] at h
    omega
  next => rfl

end Erdos41.ExactNativeGapConvolution
