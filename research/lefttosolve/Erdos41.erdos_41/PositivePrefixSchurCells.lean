module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import SchurOccupancyLayers

@[expose] public section
namespace Erdos41.PositivePrefixSchurCells
open scoped BigOperators

private theorem lift {α β : Type*} (A : Set α) (f : α → β) (s : Multiset β)
    (hs : ∀ b∈s,b∈f '' A) : ∃ t : Multiset α,t.map f=s ∧ ∀ a∈t,a∈A := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons b s ih =>
    obtain ⟨a,ha,fa⟩ := hs b (Multiset.mem_cons_self _ _)
    obtain ⟨u,hu,supported⟩ := ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
    refine ⟨a ::ₘ u,?_,?_⟩
    · rw [Multiset.map_cons,fa,hu]
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|h
      · exact ha
      · exact supported x h

private theorem shifted_sum (s : Multiset Nat) (d : Nat) :
    (s.map (fun a => a+d)).sum=s.sum+s.card*d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Multiset.card_cons,ih,Nat.add_mul,Nat.one_mul]
    omega

/-- Natural translation preserves the exact upstream all-orders multiset property. -/
theorem translate (A : Set Nat) (n d : Nat) (B : NtupleCondition A n) :
    NtupleCondition ((fun x : Nat => x+d) '' A) n := by
  intro s t hs ht sc tc total
  obtain ⟨u,hu,us⟩ := lift A (fun a => a+d) s hs
  obtain ⟨v,hv,vs⟩ := lift A (fun a => a+d) t ht
  subst s
  subst t
  rw [Multiset.card_map] at sc tc
  rw [shifted_sum,shifted_sum,sc,tc] at total
  exact congrArg (Multiset.map (fun a => a+d)) (B u v us vs sc tc (Nat.add_right_cancel total))

/-- Numbered from one, the intervals are [1,T],[T+1,2T],… . -/
noncomputable def physical (A : Set Nat) (T i : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc ((i-1)*T+1) (i*T)).filter (fun x => x∈A)

theorem cell_card (A : Set Nat) (T i : Nat) (width : 0<T) (pos : 0<i) :
    (SchurCellPacking.cell ((fun x : Nat => x+(T-1)) '' A) T i).card=(physical A T i).card := by
  classical
  let d := T-1
  have iden : (i-1)*T+T=i*T := by
    have h := congrArg (fun x : Nat => x*T) (show i-1+1=i by omega)
    simpa only [Nat.add_mul,Nat.one_mul] using h
  have equality : SchurCellPacking.cell ((fun x : Nat => x+d) '' A) T i=
      (physical A T i).image (fun x => x+d) := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨x,xa,rfl⟩,lo,up⟩ := SchurCellPacking.member.mp hy
      refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,xa⟩,rfl⟩
      · dsimp [d] at lo
        omega
      · dsimp [d] at up
        omega
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨win,xa⟩ := Finset.mem_filter.mp hx
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp win
      refine SchurCellPacking.member.mpr ⟨⟨x,xa,rfl⟩,?_,?_⟩ <;> dsimp [d] <;> omega
  rw [show T-1=d from rfl,equality]
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

noncomputable def excess (A : Set Nat) (T r k : Nat) : Nat :=
  ((Finset.Icc 1 (2*r)).filter (fun i => k≤(physical A T i).card)).card-r

theorem original (A : Set Nat) (B : NtupleCondition A 3) (T M : Nat) (width : 0<T)
    (K : Finset Nat) (sep : ∀r∈K,∀s∈K,r<s → 2*r≤s) :
    (∑ k ∈ Finset.range M,∑ r ∈ K,
      (3*(excess A T r (k+1))^2-excess A T r (k+1))*FiniteOccupancyLayers.increment k)
      ≤4*(3*T-2) := by
  classical
  let A' := (fun x : Nat => x+(T-1)) '' A
  have equal (r k : Nat) : SchurScaleBudget.excess A' T r k=excess A T r k := by
    have sets : SchurScaleBudget.above A' T r k =
        (Finset.Icc 1 (2*r)).filter (fun i => k≤(physical A T i).card) := by
      unfold SchurScaleBudget.above
      apply Finset.filter_congr
      intro i hi
      rw [show SchurCellPacking.cell A' T i =
        SchurCellPacking.cell ((fun x : Nat => x+(T-1)) '' A) T i from rfl,
        cell_card A T i width (Finset.mem_Icc.mp hi).1]
    exact congrArg (fun s : Finset Nat => s.card-r) sets
  have upstream := SchurOccupancyLayers.all_levels A' (translate A 3 (T-1) B) T M K sep
  simpa only [equal] using upstream


private noncomputable def prefix (A : Set Nat) (N : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc 1 N).filter (fun x => x∈A)

/-- The sum of the physical cell occupancies is the genuine positive
counting function in the original problem, including its upper endpoint. -/
theorem prefix_count (A : Set Nat) (T n : Nat) :
    (∑ j ∈ Finset.range n,(physical A T (j+1)).card)=(A∩Set.Icc 1 (n*T)).ncard := by
  classical
  have total : ∀ k : Nat,(∑ j ∈ Finset.range k,(physical A T (j+1)).card)=(prefix A (k*T)).card := by
    intro k
    induction k with
    | zero => simp [prefix]
    | succ k ih =>
      have next : prefix A ((k+1)*T) = prefix A (k*T) ∪ physical A T (k+1) := by
        ext x
        by_cases mem : x∈A
        · simp only [prefix,physical,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union,
            mem,and_true,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
          omega
        · simp [prefix,physical,mem]
      have dis : Disjoint (prefix A (k*T)) (physical A T (k+1)) := by
        apply Finset.disjoint_left.mpr
        intro x lo hi
        have before := (Finset.mem_Icc.mp (Finset.mem_filter.mp lo).1).2
        have after := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        rw [Nat.add_sub_cancel] at after
        omega
      rw [Finset.sum_range_succ,ih,next,Finset.card_union_of_disjoint dis]
  have same : (↑(prefix A (n*T)) : Set Nat)=A∩Set.Icc 1 (n*T) := by
    ext x
    change x∈(Finset.Icc 1 (n*T)).filter (fun x => x∈A) ↔ x∈A ∧ 1≤x ∧ x≤n*T
    rw [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [←same,Set.ncard_coe_finset]
  exact total n

end Erdos41.PositivePrefixSchurCells
#print axioms Erdos41.PositivePrefixSchurCells.translate
#print axioms Erdos41.PositivePrefixSchurCells.cell_card
#print axioms Erdos41.PositivePrefixSchurCells.original
#print axioms Erdos41.PositivePrefixSchurCells.prefix_count
