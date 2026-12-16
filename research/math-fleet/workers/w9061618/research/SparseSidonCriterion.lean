prelude
import GreedyProfile
import PrefixCompactness
import NormalizeDensity
import DiagonalWindows
import Init.Data.List.Nat.Range
import Init.Data.List.Perm

namespace DenseSidon.Sparse
open DenseSidon.Greedy

noncomputable def points (P : Nat → Prop) (N : Nat) : List Nat :=
  (List.range (N+1)).filter fun x => @decide (0<x ∧ P x) (Classical.propDecidable _)

noncomputable def count (P : Nat → Prop) (N : Nat) : Nat := (points P N).length

private theorem inside {P : Nat → Prop} {N x : Nat} : x∈points P N ↔ x≤N ∧ 0<x ∧ P x := by
  simp [points,Nat.lt_succ_iff]

private theorem unique_points (P : Nat → Prop) (N : Nat) : (points P N).Nodup :=
  List.nodup_range.filter _

theorem count_mono (P : Nat → Prop) {a b : Nat} (le : a≤b) : count P a≤count P b := by
  apply (unique_points P a).length_le_of_subset
  intro i hi
  obtain ⟨ia,pos,mem⟩ := inside.mp hi
  exact inside.mpr ⟨Nat.le_trans ia le,pos,mem⟩

private theorem count_agree {P Q : Nat → Prop} {N : Nat}
    (equal : ∀ t, 0<t → t≤N → (P t ↔ Q t)) : count P N=count Q N := by
  classical
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  have le : t≤N := Nat.le_of_lt_succ (List.mem_range.mp ht)
  change @decide (0<t ∧ P t) (Classical.propDecidable _) = @decide (0<t ∧ Q t) (Classical.propDecidable _)
  by_cases pos : 0<t
  · by_cases h : P t
    · simp [pos,h,(equal t pos le).mp h]
    · have n : ¬Q t := fun q => h ((equal t pos le).mpr q)
      simp [pos,h,n]
  · simp [pos]

def finiteSidon (m : Nat) (D : Nat → Nat) : Prop :=
  ∃ P : Nat → Prop, (∀ x, P x → 0<x ∧ x≤m) ∧ Sidon P ∧ D=count P

private theorem finite_mono {m : Nat} {D : Nat → Nat} (f : finiteSidon m D) :
    ∀ a b, a≤b → D a≤D b := by
  obtain ⟨P,_,_,rfl⟩ := f
  exact fun _ _ h => count_mono P h

/-- The original integer criterion, including its allowed multiplicative constants
and one common infinite set. The count enumerates [1,N] without duplicates. -/
def Global : Prop :=
  ∃ A : Nat → Prop, (∀ B, ∃ x, B<x ∧ A x) ∧ Sidon A ∧
    ∀ k, 2<k → ∃ C T : Nat, ∀ N, T≤N → N^(k-2)≤C^(2*k)*(count A N)^(2*k)

theorem windows_of_global (goal : Global) : Windows finiteSidon := by
  obtain ⟨A,_,sidon,bounds⟩ := goal
  have norm := DenseSidon.remove_constant (count A) bounds
  let T (k : Nat) := if h : 2<k then Classical.choose (norm k h) else 0
  refine ⟨T,?_⟩
  intro m
  let P (x : Nat) := 0<x ∧ x≤m ∧ A x
  have localSidon : Sidon P := fun a b c d ha hb hc hd => sidon a b c d ha.2.2 hb.2.2 hc.2.2 hd.2.2
  refine ⟨count P,⟨P,fun _ h => ⟨h.1,h.2.1⟩,localSidon,rfl⟩,?_⟩
  intro k N hk _ low top
  have eq : count P N=count A N := count_agree (fun t pos le =>
    ⟨fun h => h.2.2,fun h => ⟨pos,Nat.le_trans le top,h⟩⟩)
  unfold Bound
  rw [eq]
  exact Classical.choose_spec (norm k hk) N (by simpa [T,hk] using low)

theorem global_of_windows (window : Windows finiteSidon) : Global := by
  classical
  obtain ⟨T,data⟩ := window
  have chooseSet (m : Nat) : ∃ P : Nat → Prop, Sidon P ∧
      ∀ k N, 2<k → k≤m → T k≤N → N≤m → Bound (count P) k N := by
    obtain ⟨D,⟨P,_,sidon,rfl⟩,bounds⟩ := data m
    exact ⟨P,sidon,bounds⟩
  let P (m : Nat) := Classical.choose (chooseSet m)
  let f (m t : Nat) := decide (P m t)
  obtain ⟨limit,cofinal⟩ := DenseSidon.cofinal_prefix_limit f
  let A (x : Nat) := limit x=true
  have same (m t : Nat) (eq : f m t=limit t) : P m t ↔ A t := by
    change P m t ↔ limit t=true
    rw [←eq]
    change P m t ↔ decide (P m t)=true
    simp
  have sidon : Sidon A := by
    intro a b c d ha hb hc hd eq
    obtain ⟨m,_,agree⟩ := cofinal (a+b+c+d+1) 0
    exact (Classical.choose_spec (chooseSet m)).1 _ _ _ _
      ((same m a (agree _ (by omega))).2 ha) ((same m b (agree _ (by omega))).2 hb)
      ((same m c (agree _ (by omega))).2 hc) ((same m d (agree _ (by omega))).2 hd) eq
  have bounds (k N : Nat) (hk : 2<k) (hn : T k≤N) : Bound (count A) k N := by
    obtain ⟨m,up,agree⟩ := cofinal (N+1) (max k N)
    have eq : count (P m) N=count A N := count_agree (fun t _ ht => same m t (agree _ (by omega)))
    have h := (Classical.choose_spec (chooseSet m)).2 k N hk
      (Nat.le_trans (Nat.le_max_left _ _) up) hn (Nat.le_trans (Nat.le_max_right _ _) up)
    change N^(k-2)≤(count (P m) N)^(2*k) at h
    unfold Bound
    rwa [eq] at h
  refine ⟨A,?_,sidon,?_⟩
  · intro B
    apply Classical.byContradiction
    intro bad
    let N := max (T 3) ((B+1)^6+1)
    have cap : count A N≤B+1 := by
      have cover : points A N⊆List.range (B+1) := by
        intro x hx
        have hxA := (inside.mp hx).2.2
        apply List.mem_range.mpr
        have h : ¬B<x := fun lt => bad ⟨x,lt,hxA⟩
        omega
      change (points A N).length≤B+1
      simpa only [List.length_range] using (unique_points A N).length_le_of_subset cover
    have h := bounds 3 N (by decide) (Nat.le_max_left _ _)
    have three : N≤(count A N)^6 := by simpa [Bound] using h
    have cap6 := Nat.pow_le_pow_left cap 6
    have maxN : (B+1)^6+1≤N := Nat.le_max_right _ _
    omega
  · intro k hk
    exact ⟨1,T k,fun N hn => by simpa [Bound] using bounds k N hk hn⟩

/-- A single slowly increasing exponent on square-power checkpoints, on
independently chosen finite horizons, is necessary and sufficient. -/
theorem diagonal_finite_sidon_iff_global : Diagonal finiteSidon ↔ Global :=
  ⟨fun h => global_of_windows (windows_of_diagonal (fun _ _ hf => finite_mono hf) h),
    fun h => diagonal_of_windows (windows_of_global h)⟩

end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.count_mono
#print axioms DenseSidon.Sparse.global_of_windows
#print axioms DenseSidon.Sparse.diagonal_finite_sidon_iff_global
