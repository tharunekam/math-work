module
prelude
public import FrontierRationalMinimax

@[expose] public section
namespace Erdos41.FrontierExtremizer

/-- Any sharp lower bound can be strengthened by the row's whole first
entry, since translating to zero preserves all triple-sum constraints. -/
theorem translated_lower (n p q : Nat) (hn : 0<n)
    (lower : ∀g : Fin n → Nat, (∀i j,i<j → g i<g j) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) → ∃i,p*(i.val+1)^3≤q*g i)
    (f : Fin n → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a)) :
    ∃i, p*(i.val+1)^3+q*f ⟨0,hn⟩≤q*f i := by
  let s := f ⟨0,hn⟩
  let g := fun i => f i-s
  have low (i : Fin n) : s≤f i := by
    by_cases h : i.val=0
    · have eq : i=⟨0,hn⟩ := Fin.ext h
      exact eq ▸ Nat.le_refl _
    · exact Nat.le_of_lt (strict ⟨0,hn⟩ i (by change 0<i.val; omega))
  have grows (i j : Fin n) (h : i<j) : g i<g j := by
    have a := low i
    have b := strict i j h
    change f i-s<f j-s
    omega
  have back (a : Nat) (h : ∃i,g i=a) : ∃i,f i=a+s := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,(Nat.sub_add_cancel (low i)).symm⟩
  have valid : PrefixTransplant.B3 (fun a => ∃i,g i=a) := by
    intro l v hl hv
    exact FrontierNormalization.pullback_add s hb l v (fun a ha => back a (hl a ha))
      (fun a ha => back a (hv a ha))
  obtain ⟨i,forced⟩ := lower g grows valid
  refine ⟨i,?_⟩
  have eq : q*g i+q*s=q*f i := by rw [← Nat.mul_add]; exact congrArg (q*·) (Nat.sub_add_cancel (low i))
  exact eq ▸ Nat.add_le_add_right forced (q*s)

/-- Every row attaining an actual optimal rational bound starts at zero. -/
theorem first_eq_zero (n p q : Nat) (hn : 0<n) (hq : 0<q)
    (lower : ∀g : Fin n → Nat, (∀i j,i<j → g i<g j) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) → ∃i,p*(i.val+1)^3≤q*g i)
    (f : Fin n → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i, q*f i≤p*(i.val+1)^3) : f ⟨0,hn⟩=0 := by
  obtain ⟨i,h⟩ := translated_lower n p q hn lower f strict hb
  have b := bounds i
  have zero : q*f ⟨0,hn⟩≤q*0 := by simp; omega
  exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left zero hq)

/-- When just one rank has an integral equality value, every optimum row
contains the prescribed value at that rank. -/
theorem forced_coordinate (n p q : Nat) (hq : 0<q) (j : Fin n) (v : Nat)
    (exactValue : q*v=p*(j.val+1)^3)
    (onlyRank : (List.range n).all (fun i =>
      decide (p*(i+1)^3%q ≠ 0) || decide (i=j.val))=true)
    (lower : ∀g : Fin n → Nat, (∀i k,i<k → g i<g k) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) → ∃i,p*(i.val+1)^3≤q*g i)
    (f : Fin n → Nat) (strict : ∀i k,i<k → f i<f k)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i, q*f i≤p*(i.val+1)^3) : f j=v := by
  obtain ⟨i,lo⟩ := lower f strict hb
  have eq := Nat.le_antisymm (bounds i) lo
  have modzero : p*(i.val+1)^3%q=0 := by rw [← eq]; simp
  have good := List.all_eq_true.mp onlyRank i.val (List.mem_range.mpr i.isLt)
  have same : i.val=j.val := by simpa [modzero] using good
  have eqi : i=j := Fin.ext same
  subst i
  exact Nat.mul_left_cancel hq (eq.trans exactValue.symm)

theorem optimal_first (n : Nat) (hn : 0<n) (f : Fin n → Nat)
    (strict : ∀i j,i<j → f i<f j) (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bound : ∀i, FrontierRationalMinimax.common n * f i ≤
      FrontierMinimax.numerator (FrontierRationalMinimax.common n) n*(i.val+1)^3) :
    f ⟨0,hn⟩=0 :=
  first_eq_zero _ _ _ hn (FrontierRationalMinimax.common_pos _) (FrontierRationalMinimax.lower _ _
    (FrontierRationalMinimax.common_pos _) hn (FrontierRationalMinimax.cube_divides n)) f strict hb bound

/-- Every consecutive block in an infinite B₃ sequence inherits the exact
finite minimax lower bound measured from the block's own first entry. -/
theorem consecutive_block (n : Nat) (hn : 0<n) (f : Nat → Nat)
    (strict : ∀i j,i<j → f i<f j) (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (start : Nat) :
    ∃i : Fin n, FrontierMinimax.numerator (FrontierRationalMinimax.common n) n*(i.val+1)^3+
      FrontierRationalMinimax.common n*f start≤FrontierRationalMinimax.common n*f (start+i.val) := by
  let g := fun i : Fin n => f (start+i.val)
  have sub (a : Nat) (h : ∃i,g i=a) : ∃j,f j=a := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨start+i.val,rfl⟩
  have valid : PrefixTransplant.B3 (fun a => ∃i,g i=a) := by
    intro l r hl hr
    exact hb l r (fun a ha => sub a (hl a ha)) (fun a ha => sub a (hr a ha))
  have grows (i j : Fin n) (h : i<j) : g i<g j := strict _ _ (Nat.add_lt_add_left h start)
  simpa [g] using translated_lower n _ _ hn (FrontierRationalMinimax.lower _ _
    (FrontierRationalMinimax.common_pos _) hn (FrontierRationalMinimax.cube_divides n)) g grows valid

end Erdos41.FrontierExtremizer
#print axioms Erdos41.FrontierExtremizer.first_eq_zero
#print axioms Erdos41.FrontierExtremizer.optimal_first
#print axioms Erdos41.FrontierExtremizer.forced_coordinate
#print axioms Erdos41.FrontierExtremizer.consecutive_block
