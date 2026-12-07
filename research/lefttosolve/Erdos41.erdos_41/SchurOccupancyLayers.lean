module
prelude
public import SchurScaleBudget
public import FiniteOccupancyLayers

@[expose] public section
namespace Erdos41.SchurOccupancyLayers
open scoped BigOperators

def pairs (r : Nat) (S : Finset Nat) : Finset (Nat × Nat) :=
  (S ×ˢ S).filter (fun p => r<p.1+p.2 ∧ p.1+p.2∈S)

theorem mem {r x y : Nat} {S : Finset Nat} :
    (x,y)∈pairs r S ↔ x∈S ∧ y∈S ∧ r<x+y ∧ x+y∈S := by
  simp only [pairs,Finset.mem_filter,Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem pairs_card (r : Nat) (S : Finset Nat) (pos : ∀x∈S,0<x) :
    (pairs r S).card=UpperHalfSchur.count r S := by
  classical
  let D := SchurScaleBudget.rows r S
  let f (v : (c : Nat) × Nat) := (v.2,v.1-v.2)
  have read {c x : Nat} (h : Sigma.mk c x∈D) : c∈S ∧ r<c ∧ x∈S ∧ x<c ∧ c-x∈S := by
    obtain ⟨hc,hx⟩ := Finset.mem_sigma.mp h
    by_cases top : r<c
    · have h' : x∈UpperHalfSchur.fiber S c := by simpa only [if_pos top] using hx
      exact ⟨hc,top,Finset.mem_filter.mp h'⟩
    · simp only [if_neg top,Finset.notMem_empty] at hx
  have inj : Set.InjOn f (D : Set _) := by
    rintro ⟨c,x⟩ h₁ ⟨d,y⟩ h₂ eq
    obtain ⟨_,_,_,xc,_⟩ := read h₁
    obtain ⟨_,_,_,yd,_⟩ := read h₂
    have xy := congrArg Prod.fst eq
    change x=y at xy
    have r' := congrArg Prod.snd eq
    change c-x=d-y at r'
    have cd : c=d := by omega
    subst d
    subst y
    rfl
  have eq : D.image f=pairs r S := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨⟨c,a⟩,h,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hc,top,ha,lt,hd⟩ := read h
      apply mem.mpr
      have recovers : a+(c-a)=c := by omega
      rw [recovers]
      exact ⟨ha,hd,top,hc⟩
    · intro hp
      obtain ⟨hx,hy,gt,hc⟩ := mem.mp hp
      refine Finset.mem_image.mpr ⟨⟨x+y,x⟩,Finset.mem_sigma.mpr ⟨hc,?_⟩,?_⟩
      · change x∈(if r<x+y then UpperHalfSchur.fiber S (x+y) else ∅)
        rw [if_pos gt]
        have yp := pos y hy
        exact Finset.mem_filter.mpr ⟨hx,by omega,by simpa only [Nat.add_sub_cancel_left] using hy⟩
      · change (x,x+y-x)=(x,y)
        rw [Nat.add_sub_cancel_left]
  rw [←eq,Finset.card_image_of_injOn inj]
  exact SchurScaleBudget.rows_card r S

/-- All occupancy thresholds share the physical budget, with the exact
telescoping cubic weight at each level. -/
theorem all_levels (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T M : Nat) (K : Finset Nat) (sep : ∀r∈K,∀s∈K,r<s → 2*r≤s) :
    (∑ k ∈ Finset.range M,∑ r ∈ K,
      (3*(SchurScaleBudget.excess A T r (k+1))^2-SchurScaleBudget.excess A T r (k+1))*
        FiniteOccupancyLayers.increment k)≤4*(3*T-2) := by
  classical
  let n (x : Nat) := (SchurCellPacking.cell A T x).card
  let m (p : Nat × Nat) := min (n p.1) (min (n p.2) (n (p.1+p.2)))
  let S (r k : Nat) := SchurScaleBudget.above A T r (k+1)
  let t (r k : Nat) := pairs r (S r k)
  let I (r : Nat) := Finset.Icc 1 (2*r)
  let F := K.biUnion (fun r => I r ×ˢ I r)
  have sites {r k x : Nat} (h : x∈S r k) : 1≤x ∧ x≤2*r ∧ k<n x := by
    obtain ⟨hi,hq⟩ := Finset.mem_filter.mp h
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    exact ⟨lo,up,hq⟩
  have under {r : Nat} (hr : r∈K) (k : Nat) : t r k⊆F := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,_,_⟩ := mem.mp hp
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hy).1⟩⟩
  have led := FiniteOccupancyLayers.account K M F t m
    (fun r hr k _ => under hr k) (by
      rintro r hr s hs k _ ⟨x,y⟩ hp hq
      obtain ⟨_,_,rc,sc⟩ := mem.mp hp
      obtain ⟨_,_,rd,sd⟩ := mem.mp hq
      have c := (sites sc).2.1
      have d := (sites sd).2.1
      rcases lt_trichotomy r s with lt|eq|gt
      · have order := sep r hr s hs lt
        omega
      · exact eq
      · have order := sep s hs r hr gt
        omega) (by
      rintro r _ k _ ⟨x,y⟩ hp
      obtain ⟨hx,hy,_,hc⟩ := mem.mp hp
      exact lt_min (sites hx).2.2 (lt_min (sites hy).2.2 (sites hc).2.2))
  have upper := SchurCellPacking.budget A B T F (by
    rintro ⟨x,y⟩ hp
    obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp h).1).1,
      (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).1⟩)
  have charge : (∑ p ∈ F,(m p)^3)≤2*(3*T-2) := by
    refine le_trans ?_ upper
    apply Finset.sum_le_sum
    intro p _
    have a : m p≤n p.1 := min_le_left _ _
    have b : m p≤n p.2 := (min_le_right _ _).trans (min_le_left _ _)
    have c : m p≤n (p.1+p.2) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      (m p)^3 = m p*(m p*m p) := by ring
      _ ≤ _ := Nat.mul_le_mul a (Nat.mul_le_mul b c)
  have low (r k : Nat) :
      3*(SchurScaleBudget.excess A T r (k+1))^2-SchurScaleBudget.excess A T r (k+1)
        ≤2*(t r k).card := by
    let e := (S r k).card-r
    change 3*e^2-e≤2*(pairs r (S r k)).card
    rw [pairs_card r (S r k) (fun x hx => (sites hx).1)]
    by_cases more : r≤(S r k).card
    · have size : (S r k).card=r+e := by dsimp [e]; omega
      have q := UpperHalfSchur.sharp r e (S r k)
        (fun x hx => ⟨(sites hx).1,(sites hx).2.1⟩) size
      omega
    · have zero : e=0 := Nat.sub_eq_zero_of_le ((Nat.lt_of_not_ge more).le)
      simp [zero]
  have accounting := led.trans charge
  calc
    _ ≤ ∑ k ∈ Finset.range M,∑ r ∈ K,2*((t r k).card*FiniteOccupancyLayers.increment k) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro r _
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (FiniteOccupancyLayers.increment k) (low r k)
    _ = 2*(∑ k ∈ Finset.range M,∑ r ∈ K,(t r k).card*FiniteOccupancyLayers.increment k) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by omega

end Erdos41.SchurOccupancyLayers
#print axioms Erdos41.SchurOccupancyLayers.pairs_card
#print axioms Erdos41.SchurOccupancyLayers.all_levels
