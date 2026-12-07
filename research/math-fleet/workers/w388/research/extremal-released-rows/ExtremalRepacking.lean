prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.Nat.Lemmas

namespace ExtremalRepacking

/-- The cutoff restriction on a usable modulus can be instantiated by primality and p ≤ x. -/
def Covers (allowed : Nat → Prop) (h : Nat) : Prop :=
  ∃ a : Nat → Nat, ∀ n, 1 ≤ n → n ≤ h → ∃ p, allowed p ∧ n % p = a p % p

/-- Covers supplied exclusively by the rows that the repair will keep fixed. -/
def FixedHit (allowed : Nat → Prop) (a : Nat → Nat) (rows : List Nat) (n : Nat) : Prop :=
  ∃ p, allowed p ∧ p ∉ rows ∧ n % p = a p % p

private theorem singles (a : Nat → Nat) (rows sites : List Nat)
    (nodup : rows.Nodup) (budget : sites.length ≤ rows.length) :
    ∃ b : Nat → Nat, (∀ p, p ∉ rows → b p = a p) ∧
      ∀ n ∈ sites, ∃ p ∈ rows, n % p = b p % p := by
  induction rows generalizing sites a with
  | nil =>
    cases sites with
    | nil => exact ⟨a, fun _ _ => rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons n ns => simp at budget
  | cons r rs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    cases sites with
    | nil => exact ⟨a, fun _ _ => rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons t ts =>
      obtain ⟨b, same, cover⟩ := ih a ts tail (by simpa using budget)
      let c (p : Nat) := if p = r then t else b p
      refine ⟨c, ?_, ?_⟩
      · intro p hp
        have d : p ≠ r := fun e => hp (by simp [e])
        have outside : p ∉ rs := fun hr => hp (List.mem_cons_of_mem _ hr)
        simpa only [c, if_neg d] using same p outside
      · intro n hn
        cases List.mem_cons.mp hn with
        | inl e => exact ⟨r, by simp, by simp [c,e]⟩
        | inr hn =>
          obtain ⟨p,hr,hp⟩ := cover n hn
          have diff : p ≠ r := fun eq => fresh (eq ▸ hr)
          exact ⟨p,List.mem_cons_of_mem _ hr,by simpa only [c,if_neg diff] using hp⟩

structure Group where
  row : Nat
  anchor : Nat

/-- Set each grouped row to its own residue, keeping all other moduli fixed. -/
private def paint (groups : List Group) (b : Nat → Nat) : Nat → Nat :=
  match groups with
  | [] => b
  | g :: gs => fun p => if p = g.row then g.anchor else paint gs b p

private theorem paint_outside (groups : List Group) (b : Nat → Nat) (p : Nat)
    (hp : ∀ g ∈ groups, p ≠ g.row) : paint groups b p = b p := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [paint, if_neg (hp g (by simp))]
    exact ih (fun h hin => hp h (List.mem_cons_of_mem _ hin))

private theorem paint_inside (groups : List Group) (b : Nat → Nat) (g : Group)
    (hn : (groups.map Group.row).Nodup) (hg : g ∈ groups) :
    paint groups b g.row = g.anchor := by
  induction groups with
  | nil => exact False.elim (List.not_mem_nil hg)
  | cons h hs ih =>
    have split := List.nodup_cons.mp (show (h.row :: hs.map Group.row).Nodup from hn)
    cases List.mem_cons.mp hg with
    | inl e => simp [paint,e]
    | inr inside =>
      have diff : g.row ≠ h.row := fun e => split.1 (e ▸ List.mem_map.mpr ⟨g,inside,rfl⟩)
      simp only [paint, if_neg diff]
      exact ih split.2 inside

/-- An exact grouped repair. Every remaining row pays at most one of the isolated sites. -/
theorem cover_of_groups {allowed : Nat → Prop} {h : Nat} (a : Nat → Nat)
    (groups : List Group) (free sites : List Nat)
    (distinct : (groups.map Group.row).Nodup) (freeDistinct : free.Nodup)
    (apart : ∀ g ∈ groups, g.row ∉ free)
    (usable : ∀ p ∈ groups.map Group.row ++ free, allowed p)
    (partition : ∀ n, 1 ≤ n → n ≤ h →
      FixedHit allowed a (groups.map Group.row ++ free) n ∨ n ∈ sites ∨
      ∃ g ∈ groups, n % g.row = g.anchor % g.row)
    (budget : sites.length ≤ free.length) : Covers allowed h := by
  obtain ⟨b,same,single⟩ := singles a free sites freeDistinct budget
  refine ⟨paint groups b, ?_⟩
  intro n lo hi
  cases partition n lo hi with
  | inl fixed =>
    obtain ⟨p,valid,outside,hit⟩ := fixed
    have og : ∀ g ∈ groups, p ≠ g.row := fun g hg e =>
      outside (List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,e.symm⟩))
    have ofr : p ∉ free := fun hr => outside (List.mem_append_right _ hr)
    exact ⟨p,valid,by rw [paint_outside groups b p og,same p ofr]; exact hit⟩
  | inr choice =>
    cases choice with
    | inl lone =>
      obtain ⟨p,mem,hit⟩ := single n lone
      have og : ∀ g ∈ groups, p ≠ g.row := fun g hg e => apart g hg (e ▸ mem)
      exact ⟨p,usable p (List.mem_append_right _ mem),by rw [paint_outside groups b p og]; exact hit⟩
    | inr packed =>
      obtain ⟨g,mem,hit⟩ := packed
      exact ⟨g.row,usable g.row (List.mem_append_left _ (List.mem_map.mpr ⟨g,mem,rfl⟩)),
        by rw [paint_inside groups b g distinct mem]; exact hit⟩

/-- When h+1 is impossible, each disjoint packed pair uses one row and saves one row.
    The unpaired remainder must still outnumber all unused rows. -/
theorem extremal_pair_budget {allowed : Nat → Prop} {h u : Nat} (ext : ¬ Covers allowed (h+1))
    (a : Nat → Nat) (groups : List Group) (free sites : List Nat)
    (distinct : (groups.map Group.row).Nodup) (freeDistinct : free.Nodup)
    (apart : ∀ g ∈ groups, g.row ∉ free)
    (usable : ∀ p ∈ groups.map Group.row ++ free, allowed p)
    (partition : ∀ n, 1 ≤ n → n ≤ h+1 →
      FixedHit allowed a (groups.map Group.row ++ free) n ∨ n ∈ sites ∨
      ∃ g ∈ groups, n % g.row = g.anchor % g.row)
    (sizes : sites.length + 2*groups.length = u+1) :
    groups.length + (free.length + groups.length) ≤ u := by
  have shortage : ¬ sites.length ≤ free.length := fun b =>
    ext (cover_of_groups a groups free sites distinct freeDistinct apart usable partition b)
  omega

/-- Covers cannot be extended from the right while the chosen classes remain fixed. -/
theorem right_survives {allowed : Nat → Prop} {h : Nat} (ext : ¬ Covers allowed (h+1))
    (a : Nat → Nat) (interior : ∀ n, 1 ≤ n → n ≤ h → ∃ p, allowed p ∧ n % p = a p % p)
    (p : Nat) (valid : allowed p) : (h+1) % p ≠ a p % p := by
  intro same
  apply ext
  refine ⟨a, fun n low high => ?_⟩
  cases Nat.lt_or_ge h n with
  | inl large =>
    have eq : n = h+1 := by omega
    exact ⟨p,valid,eq ▸ same⟩
  | inr small => exact interior n low small

/-- Covering the left exterior would cover [1,h+1] after one common translation. -/
theorem left_survives {allowed : Nat → Prop} {h : Nat} (ext : ¬ Covers allowed (h+1))
    (a : Nat → Nat) (interior : ∀ n, 1 ≤ n → n ≤ h → ∃ p, allowed p ∧ n % p = a p % p)
    (p : Nat) (valid : allowed p) : 0 % p ≠ a p % p := by
  intro same
  apply ext
  refine ⟨fun q => a q + 1, fun n low high => ?_⟩
  have hit : ∃ q, allowed q ∧ (n-1) % q = a q % q := by
    cases Nat.eq_zero_or_pos (n-1) with
    | inl zero => exact ⟨p,valid,by simpa only [zero] using same⟩
    | inr pos => exact interior (n-1) pos (by omega)
  obtain ⟨q,good,cong⟩ := hit
  refine ⟨q,good,?_⟩
  calc n % q = ((n-1)+1)%q := by congr 1; omega
       _ = (a q + 1)%q := by rw [Nat.add_mod, cong, ← Nat.add_mod]

/-- Any partition into disjoint congruence groups and individual sites at the augmented
    boundary leaves a strict row shortage. This also covers groups of unequal sizes. -/
theorem extremal_group_budget {allowed : Nat → Prop} {h u c : Nat}
    (ext : ¬ Covers allowed (h+1)) (a : Nat → Nat) (groups : List Group) (free sites : List Nat)
    (distinct : (groups.map Group.row).Nodup) (freeDistinct : free.Nodup)
    (apart : ∀ g ∈ groups, g.row ∉ free)
    (usable : ∀ p ∈ groups.map Group.row ++ free, allowed p)
    (partition : ∀ n, 1 ≤ n → n ≤ h+1 →
      FixedHit allowed a (groups.map Group.row ++ free) n ∨ n ∈ sites ∨
      ∃ g ∈ groups, n % g.row = g.anchor % g.row)
    (sizes : sites.length + c = u+1) : free.length + c ≤ u := by
  have shortage : ¬ sites.length ≤ free.length := fun b =>
    ext (cover_of_groups a groups free sites distinct freeDistinct apart usable partition b)
  omega

end ExtremalRepacking
#print axioms ExtremalRepacking.cover_of_groups
#print axioms ExtremalRepacking.extremal_pair_budget
#print axioms ExtremalRepacking.right_survives
#print axioms ExtremalRepacking.left_survives
#print axioms ExtremalRepacking.extremal_group_budget
