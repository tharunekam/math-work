import Bands
import WeightCover

/-! An exact numerical lower bound on the total number of red indices in a 278-coloring. -/

namespace Green17Twenty
open Green17Local Green17Band85 Green17Weights

def redIndices (r : Fin 278 → Bool) :=
  (List.range 278).filter (fun i => r (Fin.ofNat 278 i))

private theorem nodup_length_le {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have pair := List.nodup_cons.mp nd
    have mem := sub x (.head _)
    have nonempty := List.length_pos_of_mem mem
    have sub' : ∀ t ∈ xs, t ∈ ys.erase x := by
      intro t ht
      have ne : t ≠ x := by intro h; subst t; exact pair.1 ht
      exact (List.mem_erase_of_ne ne).mpr (sub _ (.tail _ ht))
    have small := ih pair.2 sub'
    have shift := List.length_erase_of_mem mem
    simp only [List.length_cons]
    omega

private theorem interval_lower (r : Fin 278 → Bool) (q : Row) (n : Nat)
    (d1 : q.d=1) (endp : q.a+q.len ≤ 278) (w : Packet r q.a q.len n) :
    n ≤ ((redIndices r).filter (contains q)).length := by
  obtain ⟨l,card,dist,pts⟩ := w
  rw [←card]
  apply nodup_length_le dist
  intro i hi
  have h := pts i hi
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), h.2.2⟩, ?_⟩
  simp [contains,d1,h.1,h.2.1]

private theorem row_lower (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (q : Row) (ok : valid q) : lower q ≤ ((redIndices r).filter (contains q)).length := by
  obtain ⟨pos,lim,shape⟩ := ok
  rcases shape with len | ⟨d1,len | len⟩
  · have bound : q.a + 16*q.d < 278 := by simpa [len] using lim
    obtain ⟨j,hj⟩ := band_hit r hb 0 q.a q.d pos (by simpa using bound)
    let u := q.a+j.val*q.d
    have hle := Nat.mul_le_mul_right q.d (show j.val ≤ 16 by omega)
    have hu : u<278 := by dsimp [u]; omega
    have col : r (Fin.ofNat 278 u)=true := by simpa [red,u] using hj
    have covered : contains q u = true := by
      by_cases d1 : q.d=1
      · simp [contains,d1,len,u] <;> omega
      · simp only [contains,if_neg d1,decide_eq_true_eq]
        refine ⟨by dsimp [u]; omega, by rw [len]; dsimp [u]; omega, ?_⟩
        exact Nat.add_mul_mod_self_right q.a j.val q.d
    rw [show lower q = 1 by simp [lower,len]]
    apply List.length_pos_of_mem (a := u)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hu,col⟩,covered⟩
  · have bound : q.a+73 ≤ 278 := by simp [len,d1] at lim; omega
    apply interval_lower r q _ d1 (by simpa [len] using bound)
    simpa [len,lower] using five r hr hb q.a bound
  · have bound : q.a+85 ≤ 278 := by simp [len,d1] at lim; omega
    apply interval_lower r q _ d1 (by simpa [len] using bound)
    simpa [len,lower] using six r hr hb q.a bound

private def charge (q : Row) (ys : List Nat) := q.weight*(ys.filter (contains q)).length

private theorem charge_as_sum (q : Row) (ys : List Nat) :
    charge q ys = (ys.map fun i => if contains q i then q.weight else 0).sum := by
  induction ys with
  | nil => simp [charge]
  | cons i is ih =>
    unfold charge at ih ⊢
    cases h : contains q i <;> simp [h, Nat.mul_succ, ih, Nat.add_comm]

private theorem map_sum_add (ys : List Nat) (f g : Nat → Nat) :
    (ys.map (fun i => f i + g i)).sum = (ys.map f).sum + (ys.map g).sum := by
  induction ys with
  | nil => rfl
  | cons i is ih => simp [ih,Nat.add_assoc,Nat.add_left_comm]

private theorem zero_sum (ys : List Nat) : (ys.map (fun _ : Nat => (0 : Nat))).sum = 0 := by
  induction ys <;> simp [*]

private theorem double_count (xs : List Row) (ys : List Nat) :
    (xs.map fun q => charge q ys).sum = (ys.map fun i => load xs i).sum := by
  induction xs with
  | nil => simpa only [load,List.map_nil,List.sum_nil] using (zero_sum ys).symm
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons]
    change _ = (ys.map (fun i => (if contains q i then q.weight else 0)+load qs i)).sum
    rw [map_sum_add, ← ih, ← charge_as_sum]

private theorem lower_sum (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (xs : List Row) (ok : ∀ q ∈ xs, valid q) :
    weightedLower xs ≤ (xs.map (fun q => charge q (redIndices r))).sum := by
  induction xs with
  | nil => simp [weightedLower]
  | cons q qs ih =>
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (row_lower r hr hb q (ok _ (.head _)))
    · exact ih (fun t ht => ok t (.tail _ ht))

private theorem sum_bound (ys : List Nat) (f : Nat → Nat) (k : Nat)
    (h : ∀ i ∈ ys, f i ≤ k) : (ys.map f).sum ≤ k*ys.length := by
  induction ys with
  | nil => simp
  | cons i is ih =>
    have x := h _ (.head _)
    have y := ih (fun j hj => h _ (.tail _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem twenty_red_indices (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    20 ≤ (redIndices r).length := by
  have low := lower_sum r hr hb rows domains
  rw [score,double_count] at low
  have hi := sum_bound (redIndices r) (load rows) 1832 (fun i h =>
    capacity ⟨i, List.mem_range.mp (List.mem_filter.mp h).1⟩)
  change (List.map (fun i => load rows i) (redIndices r)).sum ≤ 1832 * (redIndices r).length at hi
  omega

#print axioms twenty_red_indices
end Green17Twenty
