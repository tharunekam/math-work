prelude
import Init.Omega
import Init.Data.List.Perm
import Init.Data.List.Nat.Range

/-!
Index the retained vertices by 0,…,k−1 and the removed vertices by k,…,k+m−1.
A four-point block destroyed by this deletion has its largest vertex in the
removed suffix. Charge its largest vertex and each of its three other vertices.
Linearity of the incidence system makes all these unordered pairs distinct.
-/
namespace OrderedFourDeletion

structure Block where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  hab : a < b
  hbc : b < c
  hcd : c < d

def Block.has (L : Block) (x : Nat) : Prop := x = L.a ∨ x = L.b ∨ x = L.c ∨ x = L.d

def Block.charge (L : Block) : List (Nat × Nat) := [(L.a, L.d), (L.b, L.d), (L.c, L.d)]

private theorem charge_spec {L : Block} {p : Nat × Nat} (h : p ∈ L.charge) :
    L.has p.1 ∧ L.has p.2 ∧ p.1 < p.2 ∧ p.2 = L.d := by
  have h1 := L.hab
  have h2 := L.hbc
  have h3 := L.hcd
  simp only [Block.charge, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [Block.has, *] <;> omega

private theorem charge_nodup (L : Block) : L.charge.Nodup := by
  have h1 := L.hab
  have h2 := L.hbc
  simp [Block.charge] <;> omega

private def externalPairs (k : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => externalPairs k m ++ (List.range (k + m)).map (fun x => (x, k + m))

private theorem mem_externalPairs {x y k m : Nat} (hxy : x < y) (hk : k ≤ y)
    (hy : y < k + m) : (x,y) ∈ externalPairs k m := by
  induction m with
  | zero => omega
  | succ m ih =>
    apply List.mem_append.mpr
    by_cases e : y = k+m
    · right
      subst y
      exact List.mem_map.mpr ⟨x, List.mem_range.mpr hxy, rfl⟩
    · left; exact ih (by omega)

/-- The number of unordered pairs of distinct vertices among the first n vertices. -/
def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => triangular n + n

private theorem external_length (k m : Nat) :
    (externalPairs k m).length + triangular k = triangular (k+m) := by
  induction m with
  | zero => simp [externalPairs]
  | succ m ih =>
    change (externalPairs k (m+1)).length + triangular k = triangular (k+m) + (k+m)
    simp only [externalPairs, List.length_append,
      List.length_map, List.length_range]
    omega

/-- Any two distinct vertices determine at most one listed block. -/
def Linear (blocks : List Block) : Prop :=
  ∀ L ∈ blocks, ∀ M ∈ blocks, ∀ x y, x < y →
    L.has x → L.has y → M.has x → M.has y → L = M

private theorem charges_nodup {ls : List Block} (hl : Linear ls) (hd : ls.Nodup) :
    (ls.flatMap Block.charge).Nodup := by
  induction ls with
  | nil => simp
  | cons L ls ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have ht : Linear ls := fun M hM N hN => hl M (List.mem_cons_of_mem _ hM) N
      (List.mem_cons_of_mem _ hN)
    apply List.nodup_append.mpr
    refine ⟨charge_nodup L, ih ht hd, ?_⟩
    intro p hp q hq e
    subst q
    obtain ⟨M,hM,hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨ha,hb,hxy,_⟩ := charge_spec hp
    obtain ⟨hc,he,_,_⟩ := charge_spec hm
    have e := hl L (List.mem_cons_self ..) M (List.mem_cons_of_mem _ hM) _ _ hxy ha hb hc he
    exact hn (e ▸ hM)

private theorem charges_length (ls : List Block) : (ls.flatMap Block.charge).length = 3 * ls.length := by
  induction ls with
  | nil => rfl
  | cons L ls ih => simp [Block.charge, ih, Nat.mul_succ, Nat.add_comm] <;> omega

/-- Removing m of the k+m vertices of a linear four-uniform hypergraph can
destroy at most one block for every three pairs touching the removed set. -/
theorem lost_blocks {k m : Nat} (ls : List Block) (hd : ls.Nodup) (hl : Linear ls)
    (hrange : ∀ L ∈ ls, k ≤ L.d ∧ L.d < k+m) :
    3 * ls.length ≤ triangular (k + m) - triangular k := by
  have hu : ls.flatMap Block.charge ⊆ externalPairs k m := by
    intro p hp
    obtain ⟨L, hm, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, hxy, hmax⟩ := charge_spec h
    have hr := hrange L hm
    exact mem_externalPairs hxy (by omega) (by omega)
  have h := (charges_nodup hl hd).length_le_of_subset hu
  rw [charges_length] at h
  have he := external_length k m
  omega

/-- Relabeling an arbitrary deleted set as a suffix makes the lost lines exactly
the ones whose largest vertex is at least k. -/
theorem deletion_bound {k m : Nat} (blocks : List Block) (hd : blocks.Nodup) (hl : Linear blocks)
    (hground : ∀ L ∈ blocks, L.d < k + m) :
    3 * (blocks.filter (fun L => decide (k ≤ L.d))).length ≤ triangular (k+m) - triangular k := by
  apply lost_blocks
  · exact List.filter_sublist.nodup hd
  · intro L hL M hM
    exact hl L (List.mem_filter.mp hL).1 M (List.mem_filter.mp hM).1
  · intro L hL
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hL
    exact ⟨of_decide_eq_true hk, hground L hm⟩

/-- A formula fixing the normalization of the number of unordered pairs. -/
theorem twice_triangular (n : Nat) : 2 * triangular n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triangular, Nat.mul_add, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem triangular_deletion (k m : Nat) :
    triangular (k+m) ≤ triangular k + m * (k+m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change triangular (k+m) + (k+m) ≤ triangular k + (m+1) * (k+m)
    rw [Nat.succ_mul]
    have hm := Nat.mul_le_mul_left m (Nat.sub_le (k+m) 1)
    omega

/-- In particular each of the m removed vertices can destroy at most
(k+m−1)/3 four-point lines in the aggregate. -/
theorem deletion_linear_bound {k m : Nat} (blocks : List Block) (hd : blocks.Nodup)
    (hl : Linear blocks) (hground : ∀ L ∈ blocks, L.d < k+m) :
    3 * (blocks.filter (fun L => decide (k ≤ L.d))).length ≤ m * (k+m-1) := by
  have h := deletion_bound blocks hd hl hground
  have h₂ := triangular_deletion k m
  omega

#print axioms deletion_bound
#print axioms twice_triangular
#print axioms deletion_linear_bound
end OrderedFourDeletion
