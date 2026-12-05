import FormalConjectures.ErdosProblems.«687»
import FormalConjectures.ErdosProblems.«854»
import Mathlib.NumberTheory.PrimeCounting

/-! The finite upper comparison between the actual Green covering maximum and the
first missing positive even gap of the same primorial, with the catalogue's noncyclic list. -/

namespace WheelGapComparison

theorem primorial_index (x : ℕ) :
    Erdos854.kthPrimorial (Nat.primeCounting x) = primorial x := by
  classical
  unfold Erdos854.kthPrimorial primorial
  apply Finset.prod_nbij' (Nat.nth Nat.Prime) (Nat.count Nat.Prime)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_nth_prime i⟩
    exact Nat.nth_lt_of_lt_count (p := Nat.Prime) (Finset.mem_range.mp hi)
  · intro p hp
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_range.mpr
    change Nat.count Nat.Prime p < Nat.count Nat.Prime (x+1)
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr
    rw [Nat.nth_count hp]
    exact Finset.mem_range.mp hx
  · intro i _
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  · intro p hp
    exact Nat.nth_count (Finset.mem_filter.mp hp).2
  · intro i _
    rfl

private def adjacentDiff (l : List ℕ) := l.zipWith (fun a b => b-a) l.tail

private theorem adjacent_witness (l : List ℕ) (sorted : l.Pairwise (· ≤ ·)) :
    ∀ d ∈ adjacentDiff l, ∃ a ∈ l, ∃ b ∈ l,
      d=b-a ∧ ∀ c ∈ l, a<c → c<b → False := by
  induction l with
  | nil => simp [adjacentDiff]
  | cons u us ih =>
    cases us with
    | nil => simp [adjacentDiff]
    | cons v vs =>
      intro d hd
      have outer := List.pairwise_cons.mp sorted
      have inner := List.pairwise_cons.mp outer.2
      change d ∈ (v-u) :: adjacentDiff (v::vs) at hd
      rcases List.mem_cons.mp hd with first | later
      · refine ⟨u,by simp,v,by simp,first,?_⟩
        intro c hc huc hcv
        rcases List.mem_cons.mp hc with hu | hc
        · omega
        rcases List.mem_cons.mp hc with hv | hc
        · omega
        have := inner.1 c hc
        omega
      · obtain ⟨a,ha,b,hb,eq,between⟩ := ih outer.2 d later
        refine ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,eq,?_⟩
        intro c hc hac hcb
        rcases List.mem_cons.mp hc with hu | hc
        · have := outer.1 a ha
          omega
        · exact between c hc hac hcb

private theorem member_coprime {P n : ℕ} :
    n ∈ Erdos235.coprimeList P ↔ n<P ∧ P.Coprime n := by
  simp [Erdos235.coprimeList]

theorem gap_width_le {x d : ℕ} (hd : d ∈ Erdos854.gapSet (primorial x)) :
    d ≤ Erdos687.Y x+1 := by
  classical
  let P := primorial x
  have hlist : d ∈ adjacentDiff (Erdos235.coprimeList P) := List.mem_toFinset.mp hd
  have sorted : (Erdos235.coprimeList P).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  obtain ⟨a,_,b,hb,dist,noMid⟩ := adjacent_witness _ sorted d hlist
  have bP := (member_coprime.mp hb).1
  have cover : Green46.IsCoveredByResidues x (d-1) := by
    refine ⟨fun p => (p-1)*a, ?_⟩
    intro n hn
    obtain ⟨nn,nd⟩ := Finset.mem_Icc.mp hn
    have lt : a+n<b := by omega
    have lo : a<a+n := by omega
    have composite : ¬P.Coprime (a+n) := by
      intro cop
      exact noMid (a+n) (member_coprime.mpr ⟨lt.trans bP,cop⟩) lo lt
    let g := P.gcd (a+n)
    have ne : g≠1 := composite
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime ne
    have pd : p ∣ g := Nat.minFac_dvd g
    have px : p≤x := hp.dvd_primorial_iff.mp (pd.trans (Nat.gcd_dvd_left P (a+n)))
    have hit : n+a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (by
      rw [Nat.add_comm n a]
      exact pd.trans (Nat.gcd_dvd_right P (a+n)))
    have same : (p-1)*a+a ≡ 0 [MOD p] := by
      rw [← Nat.succ_mul, show (p-1).succ=p by have := hp.pos; omega]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact ⟨p,px,hp,Nat.ModEq.add_right_cancel' a (hit.trans same.symm)⟩
  have bound := le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues x n})
    ⟨primorial x,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ cover
  change d-1 ≤ Erdos687.Y x at bound
  omega

theorem canonical_max_gap_le (x : ℕ) :
    Erdos854.maxGap (Erdos854.kthPrimorial (Nat.primeCounting x)) ≤ Erdos687.Y x+1 := by
  rw [primorial_index]
  apply Finset.sup_le
  intro d hd
  exact gap_width_le hd

theorem canonical_first_missing_le (x : ℕ) :
    Erdos854.minEvenNonGap (Nat.primeCounting x) ≤ Erdos687.Y x+3 := by
  classical
  let y := Erdos687.Y x
  let t := 2*((y+1)/2+1)
  have big : y+1<t := by dsimp [t]; omega
  have small : t≤y+3 := by dsimp [t]; omega
  have miss : t ∉ Erdos854.gapSet (Erdos854.kthPrimorial (Nat.primeCounting x)) := by
    rw [primorial_index]
    exact fun present => (Nat.not_lt_of_ge (gap_width_le present)) big
  let S := {n : ℕ | 0<n ∧ Even n ∧ n ∉ Erdos854.gapSet (Erdos854.kthPrimorial (Nat.primeCounting x))}
  have mem : t ∈ S := ⟨by omega, ⟨(y+1)/2+1,by dsimp [t]; omega⟩, miss⟩
  change sInf S ≤ y+3
  exact (csInf_le (show BddBelow S from ⟨0,fun _ _ => Nat.zero_le _⟩) mem).trans small

#print axioms primorial_index
#print axioms gap_width_le
#print axioms canonical_max_gap_le
#print axioms canonical_first_missing_le

end WheelGapComparison
