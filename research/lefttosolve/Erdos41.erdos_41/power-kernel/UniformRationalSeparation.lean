module
prelude
public import SignedRationalPowers

@[expose] public section
namespace Erdos41.UniformRationalSeparation
open RationalGapWalk SignedRationalPowers

def factor (p q K : Nat) : Nat := 2*p^(cap p q K K 0)

private theorem early (p q m E : Nat) (qp : q≤p) (le : m≤E) :
    p^m*q^(E-m)≤p^E := by
  have r : m+(E-m)=E := Nat.add_sub_of_le le
  calc
    _ ≤ p^m*p^(E-m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qp _)
    _ = _ := (Nat.pow_add ..).symm.trans (congrArg (fun k => p^k) r)

private theorem ordered_aux (p q K m : Nat) (hq : 0<q) (hp : q<p)
    (N D : Nat) (xs : List Atom) (lengthN : xs.length≤N) (lengthK : xs.length≤K)
    (bounds : ∀ u∈xs, m≤u.index ∧ u.index≤D)
    (ordered : xs.Pairwise (fun a b => b.index≤a.index)) (nz : raw p q D xs≠0) :
    p^m*q^(D-m)≤factor p q K*(raw p q D xs).natAbs := by
  induction N generalizing D xs with
  | zero =>
    have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    exact False.elim (nz (by simp [nil,raw]))
  | succ N ih =>
    cases xs with
    | nil => exact False.elim (nz (by simp [raw]))
    | cons first ts =>
      let E:=first.index
      have all := List.pairwise_cons.mp ordered
      have me := (bounds first (by simp)).1
      have ED := (bounds first (by simp)).2
      have subs (u : Atom) (hu : u∈first::ts) : u.index≤E := by
        rcases List.mem_cons.mp hu with rfl|tail
        · exact Nat.le_refl _
        · exact all.1 u tail
      have scaled := scale p q D E (first::ts) ED subs
      have normNe : raw p q E (first::ts)≠0 := by
        intro e
        exact nz (by rw [scaled,e,Int.mul_zero])
      have normalized : p^m*q^(E-m)≤factor p q K*(raw p q E (first::ts)).natAbs := by
        by_cases clean : Clean (value p q E) (value p q E first) ts
        · have lc : ts.length≤K := by simp only [List.length_cons] at lengthK; omega
          exact Nat.le_trans (early p q m E (Nat.le_of_lt hp) me)
            (clean_bound p q K first ts hq hp lc all.1 all.2 clean)
        · obtain ⟨before,after,joined,zero⟩ := cut clean
          have saved : raw p q E (first::ts)=raw p q E after := by
            simp only [raw,joined,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
              ←Int.add_assoc,zero,Int.zero_add]
          have afterIn (a : Atom) (ha : a∈after) : a∈first::ts := by
            rw [joined]
            exact List.mem_cons_of_mem first (List.mem_append_right before ha)
          have sortedAfter : after.Pairwise (fun a b : Atom => b.index≤a.index) :=
            (List.pairwise_append.mp (joined ▸ all.2)).2.1
          rw [joined,List.length_cons,List.length_append] at lengthN lengthK
          have smaller := ih E after (by omega) (by omega)
            (fun u hu => ⟨(bounds u (afterIn u hu)).1,subs u (afterIn u hu)⟩)
            sortedAfter (fun zeroAfter => normNe (saved.trans zeroAfter))
          exact saved.symm ▸ smaller
      have exp : D-m=(D-E)+(E-m) := by dsimp [E] at *; omega
      have split : q^(D-m)=q^(D-E)*q^(E-m) :=
        (congrArg (fun k => q^k) exp).trans (Nat.pow_add ..)
      rw [scaled,Int.natAbs_mul,Int.natAbs_natCast,split]
      calc
        _ = q^(D-E)*(p^m*q^(E-m)) := by ac_rfl
        _ ≤ q^(D-E)*(factor p q K*(raw p q E (first::ts)).natAbs) := Nat.mul_le_mul_left _ normalized
        _ = _ := by ac_rfl

private theorem perm_sum (xs ys : List Int) (permutation : xs.Perm ys) : xs.sum=ys.sum := by
  induction permutation with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp [Int.add_left_comm]
  | trans _ _ first second => exact first.trans second

/-- Uniform effective spacing from zero for every nonzero signed sum of
at most K rational powers whose exponents are at least m. The integer
inequality is expressed in an arbitrary common denominator q^D. -/
theorem bound (p q K m D : Nat) (xs : List Atom) (hq : 0<q) (hp : q<p)
    (lengthK : xs.length≤K) (ranges : ∀ u∈xs, m≤u.index ∧ u.index≤D)
    (nz : raw p q D xs≠0) :
    p^m*q^(D-m)≤factor p q K*(raw p q D xs).natAbs := by
  let cmp (a b : Atom) := decide (b.index≤a.index)
  let ys:=xs.mergeSort cmp
  have permutation : ys.Perm xs := List.mergeSort_perm xs cmp
  have sorted : ys.Pairwise (fun a b : Atom => b.index≤a.index) := by
    have h:=List.pairwise_mergeSort (le:=cmp)
      (fun a b c ab bc => by simp [cmp] at * <;> omega)
      (fun a b => by simp [cmp] <;> omega) xs
    simpa [ys,cmp] using h
  have equal : raw p q D ys=raw p q D xs := perm_sum _ _ (permutation.map _)
  rw [←equal]
  exact ordered_aux p q K m hq hp K D ys (permutation.length_eq ▸ lengthK)
    (permutation.length_eq ▸ lengthK) (fun u hu => ranges u (permutation.mem_iff.mp hu))
    sorted (fun zero => nz (equal.symm.trans zero))

end Erdos41.UniformRationalSeparation
#print axioms Erdos41.UniformRationalSeparation.bound
