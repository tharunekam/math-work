import PatternFiberUniqueness
import Init.ByCases

namespace Erdos41.PatternFiberEncoding

open Erdos41.PatternFiberUniqueness

abbrev Point := Nat × Nat
abbrev Column := Nat × (Point → Nat)

def value : List (Nat × Nat) → Nat
  | [] => 0
  | (base, digit) :: tail => digit + base * value tail

def Fits (data : List (Nat × Nat)) : Prop := ∀ p ∈ data, p.2 < p.1

theorem value_injective {l r : List (Nat × Nat)}
    (bases : l.map Prod.fst = r.map Prod.fst) (hl : Fits l) (hr : Fits r)
    (same : value l = value r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => simp at bases
  | cons x xs ih =>
    cases r with
    | nil => simp at bases
    | cons y ys =>
      rcases x with ⟨b, d⟩
      rcases y with ⟨c, e⟩
      change b :: xs.map Prod.fst = c :: ys.map Prod.fst at bases
      have hbc := (List.cons.inj bases).1
      subst c
      have hd : d < b := hl (b,d) (by simp)
      have he : e < b := hr (b,e) (by simp)
      have hde : d = e := by
        simpa only [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
          Nat.mod_eq_of_lt he] using congrArg (fun n => n % b) same
      subst e
      have ht : b * value xs = b * value ys := Nat.add_left_cancel same
      have htail : xs = ys := ih (List.cons.inj bases).2
        (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        (fun p hp => hr p (List.mem_cons_of_mem _ hp))
        (Nat.mul_left_cancel (by omega) ht)
      rw [htail]

def position : List Column → Point → Nat
  | [], _ => 0
  | (b,f) :: cols, p => f p + b * position cols p

def columnSums (cols : List Column) (xs : List Point) : List (Nat × Nat) :=
  cols.map fun q => (q.1, (xs.map q.2).sum)

theorem sum_add_mul (f g : Point → Nat) (b : Nat) (xs : List Point) :
    (xs.map (fun p => f p + b * g p)).sum =
      (xs.map f).sum + b * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega

theorem sum_position (cols : List Column) (xs : List Point) :
    (xs.map (position cols)).sum = value (columnSums cols xs) := by
  induction cols with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [position, columnSums, value] using ih
  | cons head cols ih =>
    rcases head with ⟨b,f⟩
    change (xs.map (fun p => f p + b * position cols p)).sum =
      (xs.map f).sum + b * value (columnSums cols xs)
    rw [sum_add_mul, ih]

theorem sum_le_site_bound (f : Point → Nat) (m : Nat) (xs : List Point)
    (bound : ∀ p ∈ xs, f p ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := bound x (by simp)
    have ht := ih (fun p hp => bound p (List.mem_cons_of_mem x hp))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hh ht

/-- Standard radix h*m+1 suffices if the maximum single-site digit is m. -/
theorem fits_from_site_bounds (cols : List Column) (xs : List Point) (h : Nat)
    (bound : Column → Nat) (lh : xs.length ≤ h)
    (hp : ∀ q ∈ cols, ∀ p ∈ xs, q.2 p ≤ bound q)
    (room : ∀ q ∈ cols, h * bound q < q.1) : Fits (columnSums cols xs) := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (sum_le_site_bound q.2 (bound q) xs (hp q hq))
      (Nat.mul_le_mul_right _ lh)) (room q hq)

def tag (a : Nat) (p : Point) : Nat := if p.1 = a then p.2 else 0

theorem sum_tag (a : Nat) (xs : List Point) :
    (xs.map (tag a)).sum = (fiber a xs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,j⟩
    by_cases hi : i = a <;> simp [tag, fiber, hi, ih]

def columns (base : Nat) (radix : Nat → Nat) (keys : List Nat) : List Column :=
  (base, Prod.fst) :: keys.map (fun a => (radix a, tag a))

theorem no_fiber {a : Nat} {keys : List Nat} {xs : List Point}
    (absent : a ∉ keys) (cover : ∀ p ∈ xs, p.1 ∈ keys) : fiber a xs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  exact absent (cover (a,b) ((mem_fiber a b xs).mp hb))

/-- A single integer mixed-radix label preserves the full B_h condition whenever
the source coordinate and all private tag coordinates fit their allotted bases
after summing. All integer coefficient sums are computed from the input points. -/
theorem positional_unique {h base : Nat} {A : Nat → Prop} {S : Nat → Nat → Prop}
    (source : BoundedUnique h A) (stencils : ∀ a, BoundedUnique h (S a))
    (radix : Nat → Nat) (keys : List Nat) (l r : List Point)
    (hl : ∀ p ∈ l, A p.1 ∧ S p.1 p.2) (hr : ∀ p ∈ r, A p.1 ∧ S p.1 p.2)
    (kl : ∀ p ∈ l, p.1 ∈ keys) (kr : ∀ p ∈ r, p.1 ∈ keys)
    (lh : l.length ≤ h) (len : l.length = r.length)
    (fl : Fits (columnSums (columns base radix keys) l))
    (fr : Fits (columnSums (columns base radix keys) r))
    (equal : (l.map (position (columns base radix keys))).sum =
      (r.map (position (columns base radix keys))).sum) : l.Perm r := by
  let cols := columns base radix keys
  have hsum : value (columnSums cols l) = value (columnSums cols r) := by
    simpa only [sum_position, cols] using equal
  have hbase : (columnSums cols l).map Prod.fst =
      (columnSums cols r).map Prod.fst := by
    simp [columnSums, List.map_map, Function.comp_def]
  have hs := value_injective hbase fl fr hsum
  have eqcols : ∀ q ∈ cols, (q.1,(l.map q.2).sum) = (q.1,(r.map q.2).sum) :=
    List.map_inj_left.mp hs
  apply perm_of_source_and_fiber_sums source stencils l r hl hr lh len
  · exact congrArg Prod.snd (eqcols (base,Prod.fst) (by simp [cols, columns]))
  · intro a
    by_cases ha : a ∈ keys
    · have hin : (radix a, tag a) ∈ cols := by
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      simpa only [sum_tag] using congrArg Prod.snd (eqcols (radix a,tag a) hin)
    · rw [no_fiber ha kl, no_fiber ha kr]

#print axioms Erdos41.PatternFiberEncoding.value_injective
#print axioms Erdos41.PatternFiberEncoding.fits_from_site_bounds
#print axioms Erdos41.PatternFiberEncoding.positional_unique

end Erdos41.PatternFiberEncoding
