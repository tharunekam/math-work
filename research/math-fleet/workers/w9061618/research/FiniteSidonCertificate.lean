prelude
import OrderedCoverage
import Init.Data.List.Sort.Lemmas
import Init.Data.List.Perm

namespace DenseSidon.FiniteCertificate
open DenseSidon.Greedy

def increasingFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | x::xs => decide (lo<x) && increasingFrom x xs

def increasing : List Nat → Bool
  | [] => true
  | x::xs => increasingFrom x xs

private theorem increasing_spec (ys : List Nat) (lo : Nat) (h : increasingFrom lo ys=true) :
    (∀ z, z∈ys → lo<z) ∧ ys.Pairwise (·<·) := by
  induction ys generalizing lo with
  | nil => exact ⟨fun _ hm => nomatch hm,List.Pairwise.nil⟩
  | cons y ys ih =>
    have cut := Bool.and_eq_true_iff.mp (show (decide (lo<y) && increasingFrom y ys)=true from h)
    have lt : lo<y := of_decide_eq_true cut.1
    obtain ⟨above,ordered⟩ := ih y cut.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨above,ordered⟩⟩
    intro z hz
    cases List.mem_cons.mp hz with
    | inl e => cases e; exact lt
    | inr tail => exact Nat.lt_trans lt (above _ tail)

private theorem increasing_nodup (xs : List Nat) (h : increasing xs=true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons a xs =>
    have ordered : (a::xs).Pairwise (·<·) := List.pairwise_cons.mpr (increasing_spec xs a h)
    exact ordered.imp (fun lt => Nat.ne_of_lt lt)

theorem nodup_of_test (xs : List Nat) (ok : increasing (xs.mergeSort (fun a b => decide (a≤b)))=true) :
    xs.Nodup :=
  (List.mergeSort_perm xs _).nodup_iff.mp (increasing_nodup _ ok)

/-- Unique unordered pair sums (including doubles) certify the full Sidon
predicate without evaluating its universal quantifiers over Nat. -/
theorem sidon_of_pairSums {xs : List Nat} (h : (pairSums xs).Nodup) :
    Sidon (fun x => x∈xs) := by
  induction xs with
  | nil => intro _ _ _ _ impossible; cases impossible
  | cons x xs ih =>
    obtain ⟨_,tail,disjoint⟩ := List.nodup_append.mp h
    have old {t : Nat} (mem : t∈x::xs) (ne : t≠x) : t∈xs :=
      (List.mem_cons.mp mem).resolve_left ne
    have cross {y u v : Nat} (mem : y∈x::xs) (hu : u∈xs) (hv : v∈xs) (eq : x+y=u+v) : False :=
      disjoint _ (List.mem_map.mpr ⟨y,mem,rfl⟩) _ (sum_mem hu hv) eq
    intro a b c d ha hb hc hd eq
    by_cases ab : a=x ∨ b=x
    · by_cases cd : c=x ∨ d=x
      · rcases ab with e|e <;> rcases cd with f|f <;> omega
      · have co := old hc (fun e => cd (Or.inl e))
        have do' := old hd (fun e => cd (Or.inr e))
        cases ab with
        | inl e => exact False.elim (cross hb co do' (by omega))
        | inr e => exact False.elim (cross ha co do' (by omega))
    · have ao := old ha (fun e => ab (Or.inl e))
      have bo := old hb (fun e => ab (Or.inr e))
      by_cases cd : c=x ∨ d=x
      · cases cd with
        | inl e => exact False.elim (cross hd ao bo (by omega))
        | inr e => exact False.elim (cross hc ao bo (by omega))
      · exact ih tail _ _ _ _ ao bo (old hc (fun e => cd (Or.inl e)))
          (old hd (fun e => cd (Or.inr e))) eq

end DenseSidon.FiniteCertificate
#print axioms DenseSidon.FiniteCertificate.nodup_of_test
#print axioms DenseSidon.FiniteCertificate.sidon_of_pairSums
