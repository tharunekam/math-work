module

public import ProjectiveRadixBounds
public import PrefixTransplant

@[expose] public section
namespace Erdos41.ProjectiveRadix

open PrefixTransplant (Supported)

/-- Uniqueness of unordered sums with exactly h terms, with repeats. -/
def UniqueAt (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, Supported P u → Supported P v →
    u.length = h → v.length = h → u.sum = v.sum → u.Perm v

/-- A high chart and its scalar-coordinate function can be attached to P. -/
def Extension (P Q : Nat → Prop) (f : Nat → Nat) (h q m x : Nat) : Prop :=
  P x ∨ ∃ p, Q p ∧ x = radix h q m * p + (tag h q m + f p)

private theorem sum_perm {u v : List Nat} (e : u.Perm v) : u.sum = v.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b t => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem short {h : Nat} {P : Nat → Prop} (hp : UniqueAt h P)
    (seed : Nat) (seedP : P seed) {u v : List Nat} (hu : Supported P u) (hv : Supported P v)
    (eqLen : u.length = v.length) (le : u.length ≤ h) (eqSum : u.sum = v.sum) : u.Perm v := by
  let extra := List.replicate (h - u.length) seed
  have he : Supported P extra := by
    intro x hx
    have hs := List.eq_of_mem_replicate hx
    simpa [hs] using seedP
  have lift (a : List Nat) (ha : Supported P a) : Supported P (extra ++ a) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact he x hx
    · exact ha x hx
  apply (List.perm_append_left_iff extra).mp
  apply hp _ _ (lift _ hu) (lift _ hv)
  · simp only [extra, List.length_append, List.length_replicate]; omega
  · simp only [extra, List.length_append, List.length_replicate]; omega
  · simp [eqSum]

private theorem bounded_sum (a : List Nat) (m : Nat) (ha : ∀ x ∈ a, x ≤ m) :
    a.sum ≤ m * a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := ha x (by simp)
    have ht := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem zero_sum (a : List Nat) (hz : a.length = 0) : a.sum = 0 := by
  cases a <;> simp_all

private theorem fresh_sum (b t : Nat) (f : Nat → Nat) (y : List Nat) :
    (y.map (fun p => b * p + (t + f p))).sum = b * y.sum + (t * y.length + (y.map f).sum) := by
  induction y with
  | nil => simp
  | cons x y ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ, ih]
    omega

private theorem log_sum (r : Nat) (f : Nat → Nat) (y : List Nat) :
    (y.map (fun p => p + r * f p)).sum = y.sum + r * (y.map f).sum := by
  induction y with
  | nil => simp
  | cons x y ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    omega

private theorem decompose {P Q : Nat → Prop} {f : Nat → Nat} {h q m : Nat}
    (s : List Nat) (hs : Supported (Extension P Q f h q m) s) :
    ∃ u y, Supported P u ∧ Supported Q y ∧
      s.Perm (u ++ y.map (fun p => radix h q m * p + (tag h q m + f p))) := by
  induction s with
  | nil => exact ⟨[], [], by simp [Supported], by simp [Supported], .nil⟩
  | cons a s ih =>
    obtain ⟨u,y,hu,hy,he⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    rcases hs a (by simp) with ha | ⟨x,hx,rfl⟩
    · refine ⟨a::u,y,?_,hy,he.cons a⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzu
      · exact ha
      · exact hu _ hzu
    · refine ⟨u,x::y,hu,?_,List.perm_cons_append_cons _ he⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hx
      · exact hy _ hzy

/-- A bounded old B_h row extends across every such projective chart.
The high-coordinate chart is unique below order h. At order h, the joint
high and scalar-coordinate logarithm is unique. -/
theorem extension {h q m r : Nat} {P Q : Nat → Prop} {f : Nat → Nat}
    (old : UniqueAt h P) (seed : Nat) (seedP : P seed)
    (oldBound : ∀ x, P x → x ≤ m) (digitBound : ∀ x, Q x → f x ≤ q)
    (projective : ∀ y z : List Nat, Supported Q y → Supported Q z →
      y.length = z.length → y.length < h → y.sum = z.sum → y.Perm z)
    (affine : ∀ y z : List Nat, Supported Q y → Supported Q z →
      y.length = h → z.length = h →
      (y.map (fun p => p + r * f p)).sum = (z.map (fun p => p + r * f p)).sum → y.Perm z) :
    UniqueAt h (Extension P Q f h q m) := by
  intro a b ha hb la lb eqSum
  obtain ⟨u,y,hu,hy,pa⟩ := decompose a ha
  obtain ⟨v,z,hv,hz,pb⟩ := decompose b hb
  have al := pa.length_eq
  have bl := pb.length_eq
  simp only [List.length_append, List.length_map] at al bl
  have eqn := (sum_perm pa).symm.trans (eqSum.trans (sum_perm pb))
  simp only [List.sum_append, fresh_sum] at eqn
  have bound (w k : List Nat) (hw : Supported P w) (hk : Supported Q k)
      (lengths : w.length + k.length = h) :
      w.sum + (k.map f).sum ≤ q * k.length + h * m := by
    have wb := bounded_sum w m (fun x hx => oldBound x (hw x hx))
    have kb := bounded_sum (k.map f) q (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact digitBound p (hk p hp))
    simp only [List.length_map] at kb
    have wm := Nat.mul_le_mul_left m (show w.length ≤ h by omega)
    rw [Nat.mul_comm m h] at wm
    omega
  have cy : y.length ≤ h := by omega
  have cz : z.length ≤ h := by omega
  obtain ⟨counts,high,residual⟩ := separate cy cz (bound u y hu hy (by omega))
    (bound v z hv hz (by omega)) (zero_sum y) (zero_sum z) (by omega)
  have fresh : y.Perm z := by
    by_cases small : y.length < h
    · exact projective _ _ hy hz counts small high
    · have lu : u.length = 0 := by omega
      have lv : v.length = 0 := by omega
      have zu := zero_sum u lu
      have zv := zero_sum v lv
      have same : (y.map f).sum = (z.map f).sum := by omega
      apply affine _ _ hy hz (by omega) (by omega)
      rw [log_sum, log_sum, high, same]
  have same := sum_perm (fresh.map f)
  have oldPerm := short old seed seedP hu hv (by omega) (by omega) (by omega)
  exact pa.trans ((oldPerm.append (fresh.map _)).trans pb.symm)

/-- At order three this is definitionally the fleet's upstream-facing list B₃ predicate. -/
theorem extension_three (P Q : Nat → Prop) (f : Nat → Nat) (q m : Nat)
    (a : UniqueAt 3 (Extension P Q f 3 q m)) :
    PrefixTransplant.B3 (Extension P Q f 3 q m) := a

#print axioms extension
#print axioms extension_three
end Erdos41.ProjectiveRadix
