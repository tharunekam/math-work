module
prelude
public import SchurCellPacking
public import UpperHalfSchur
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Erdos41.SchurScaleBudget
open scoped BigOperators

def rows (r : Nat) (S : Finset Nat) : Finset ((c : Nat) × Nat) :=
  S.sigma (fun c => if r<c then UpperHalfSchur.fiber S c else ∅)

theorem rows_card (r : Nat) (S : Finset Nat) :
    (rows r S).card=UpperHalfSchur.count r S := by
  unfold rows UpperHalfSchur.count
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  by_cases above : r<c
  · simp only [if_pos above]
  · simp only [if_neg above,Finset.card_empty]

/-- Charge disjoint upper-half intervals of indices to the same physical
signed-output budget. Every r contributes its own occupancy threshold w(r)
and its own excess e(r) over half of the first 2r cells. -/
theorem multiscale (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Nat) (K : Finset Nat) (S : Nat → Finset Nat) (e w : Nat → Nat)
    (separate : ∀ r∈K,∀ s∈K,r<s → 2*r≤s)
    (inside : ∀ r∈K,∀ x∈S r,1≤x ∧ x≤2*r)
    (size : ∀ r∈K,(S r).card=r+e r)
    (heavy : ∀ r∈K,∀ x∈S r,w r≤(SchurCellPacking.cell A T x).card) :
    (∑ r ∈ K,(3*(e r)^2-e r)*(w r)^3)≤4*(3*T-2) := by
  classical
  let D := K.sigma fun r => rows r (S r)
  let pair (d : (r : Nat) × ((c : Nat) × Nat)) := (d.2.2,d.2.1-d.2.2)
  let F := D.image pair
  have read {r c x : Nat} (mem : Sigma.mk r (Sigma.mk c x) ∈ D) :
      r∈K ∧ c∈S r ∧ r<c ∧ x∈S r ∧ x<c ∧ c-x∈S r := by
    obtain ⟨hr,block⟩ := Finset.mem_sigma.mp mem
    obtain ⟨hc,hx⟩ := Finset.mem_sigma.mp block
    by_cases top : r<c
    · have good : x∈UpperHalfSchur.fiber (S r) c := by simpa only [if_pos top] using hx
      exact ⟨hr,hc,top,Finset.mem_filter.mp good⟩
    · simp only [if_neg top,Finset.notMem_empty] at hx
  have inj : Set.InjOn pair (D : Set _) := by
    rintro ⟨r,c,x⟩ h₁ ⟨s,d,y⟩ h₂ eq
    obtain ⟨hr,hc,rc,_,xc,_⟩ := read h₁
    obtain ⟨hs,hd,sd,_,yd,_⟩ := read h₂
    have xy := congrArg Prod.fst eq
    change x=y at xy
    have rem := congrArg Prod.snd eq
    change c-x=d-y at rem
    have cd : c=d := by omega
    have cr := (inside r hr c hc).2
    have ds := (inside s hs d hd).2
    have rs : r=s := by
      rcases lt_trichotomy r s with lt|same|gt
      · have h := separate r hr s hs lt
        omega
      · exact same
      · have h := separate s hs r hr gt
        omega
    subst s
    subst d
    subst y
    rfl
  let n (x : Nat) := (SchurCellPacking.cell A T x).card
  let cost (q : Nat × Nat) := n q.1*(n q.2*n (q.1+q.2))
  have lower {r c x : Nat} (mem : Sigma.mk r (Sigma.mk c x)∈D) :
      (w r)^3≤cost (pair ⟨r,c,x⟩) := by
    obtain ⟨hr,hc,_,hx,lt,hd⟩ := read mem
    change (w r)^3≤n x*(n (c-x)*n (x+(c-x)))
    rw [show x+(c-x)=c by omega]
    calc
      (w r)^3 = w r*(w r*w r) := by ring
      _ ≤ _ := Nat.mul_le_mul (heavy r hr x hx)
        (Nat.mul_le_mul (heavy r hr (c-x) hd) (heavy r hr c hc))
  have green : (∑ g ∈ D,(w g.1)^3)≤∑ q ∈ F,cost q := by
    change (∑ g ∈ D,(w g.1)^3)≤∑ q ∈ D.image pair,cost q
    rw [Finset.sum_image inj]
    apply Finset.sum_le_sum
    rintro ⟨r,c,x⟩ mem
    exact lower mem
  have total := SchurCellPacking.budget A B T F (by
    intro p hp
    obtain ⟨⟨r,c,x⟩,mem,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hr,_,_,hx,_,hd⟩ := read mem
    exact ⟨(inside r hr x hx).1,(inside r hr (c-x) hd).1⟩)
  have caps : (∑ r ∈ K,(UpperHalfSchur.count r (S r))*(w r)^3)≤2*(3*T-2) := by
    have bound := green.trans (show (∑ q ∈ F,cost q)≤2*(3*T-2) from total)
    simpa only [D,Finset.sum_sigma,Finset.sum_const,Nat.nsmul_eq_mul,rows_card] using bound
  calc
    (∑ r ∈ K,(3*(e r)^2-e r)*(w r)^3)
      ≤ ∑ r ∈ K,2*((UpperHalfSchur.count r (S r))*(w r)^3) := by
        apply Finset.sum_le_sum
        intro r hr
        have c := UpperHalfSchur.sharp r (e r) (S r) (inside r hr) (size r hr)
        have q : 3*(e r)^2-e r≤2*UpperHalfSchur.count r (S r) := by omega
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((w r)^3) q
    _ = 2*∑ r ∈ K,(UpperHalfSchur.count r (S r))*(w r)^3 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by omega


/-- The exact occupancy superlevel set in the first 2r cells. -/
noncomputable def above (A : Set Nat) (T r k : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc 1 (2*r)).filter (fun i => k≤(SchurCellPacking.cell A T i).card)

noncomputable def excess (A : Set Nat) (T r k : Nat) : Nat :=
  (above A T r k).card-r

/-- A direct unconditional bound written in the observed cell counts. -/
theorem actual (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Nat) (K : Finset Nat) (w : Nat → Nat)
    (separate : ∀ r∈K,∀ s∈K,r<s → 2*r≤s) :
    (∑ r ∈ K,(3*(excess A T r (w r))^2-excess A T r (w r))*(w r)^3)≤4*(3*T-2) := by
  classical
  let S (r : Nat) := above A T r (w r)
  let e (r : Nat) := excess A T r (w r)
  let J := K.filter (fun r => r≤(S r).card)
  have sub : J⊆K := Finset.filter_subset _ _
  have total := multiscale A B T J S e w
    (fun r hr s hs lt => separate r (sub hr) s (sub hs) lt) (by
      intro r _ x hx
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1) (by
      intro r hr
      have le := (Finset.mem_filter.mp hr).2
      change (S r).card = r+((S r).card-r)
      omega) (by
      intro r _ x hx
      exact (Finset.mem_filter.mp hx).2)
  let f (r : Nat) := (3*(e r)^2-e r)*(w r)^3
  have restrict : (∑ r ∈ J,f r) = ∑ r ∈ K,f r := by
    apply Finset.sum_subset sub
    intro r hr absent
    have less : (S r).card<r := Nat.lt_of_not_ge
      (fun h => absent (Finset.mem_filter.mpr ⟨hr,h⟩))
    have off : e r=0 := Nat.sub_eq_zero_of_le less.le
    simp [f,off]
  change (∑ r ∈ K,f r)≤4*(3*T-2)
  rw [←restrict]
  exact total

end Erdos41.SchurScaleBudget
#print axioms Erdos41.SchurScaleBudget.multiscale
#print axioms Erdos41.SchurScaleBudget.actual
