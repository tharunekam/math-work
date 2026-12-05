module
prelude
public import GlobalCubicCertificate
public import FrontierMinimax

@[expose] public section
namespace Erdos41.GlobalCubicValue

/-- An explicit attaining row supplies the upper half of the optimizer
certificate at the same denominator. -/
theorem upper {r : List Nat} {n p q witness : Nat}
    (hq : 0<q) (hr : GlobalCubicCertificate.Attains r n p q witness) :
    FrontierMinimax.numerator q n≤p := by
  obtain ⟨len,ordered,hB,all,_,_⟩ := hr
  have idBound (i : Fin n) : i.val<r.length := by simp [len]
  have point (i : Fin n) : q*r[i.val]'(idBound i)≤p*(i.val+1)^3 := by
    have h := of_decide_eq_true (List.all_eq_true.mp all i.val (List.mem_range.mpr i.isLt))
    simpa [idBound i] using h
  let f : (i : Fin n) → Fin (FrontierMinimax.deadline q p (i.val+1)+1) := fun i =>
    ⟨r[i.val]'(idBound i),Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr
      (by simpa only [Nat.mul_comm q] using point i))⟩
  apply (FrontierMinimax.numerator_iff q n p hq).mpr
  refine ⟨f,?_,?_⟩
  · intro i j h
    exact List.pairwise_iff_getElem.mp ordered i.val j.val (idBound i) (idBound j) h
  · have inside (a : Nat) (ha : ∃i, (f i).val=a) : a∈r := by
      obtain ⟨i,rfl⟩ := ha
      exact List.mem_iff_getElem.mpr ⟨i.val,idBound i,rfl⟩
    intro l v hl hv
    exact hB l v (fun a ha => inside a (hl a ha)) (fun a ha => inside a (hv a ha))

/-- A sharp lower/upper global row theorem fixes the optimizer's exact return
value, without rerunning binary search or computing massive loose deadlines. -/
theorem exact {r : List Nat} {n p q witness : Nat} (hq : 0<q)
    (sharp : (∀f : Fin n → Nat, (∀i j,i<j → f i<f j) →
      PrefixTransplant.B3 (fun a => ∃i,f i=a) → ∃i,p*(i.val+1)^3≤q*f i) ∧
      GlobalCubicCertificate.Attains r n p q witness) :
    FrontierMinimax.numerator q n=p := by
  apply Nat.le_antisymm (upper hq sharp.2)
  let opt := FrontierMinimax.numerator q n
  obtain ⟨f,strict,hB⟩ := (FrontierMinimax.numerator_iff q n opt hq).mp (Nat.le_refl _)
  obtain ⟨i,low⟩ := sharp.1 (fun i => (f i).val) strict hB
  have cap := (Nat.le_div_iff_mul_le hq).mp (show (f i).val≤opt*(i.val+1)^3/q from
    Nat.le_of_lt_succ (f i).isLt)
  have both : p*(i.val+1)^3≤opt*(i.val+1)^3 := by
    rw [Nat.mul_comm (f i).val q] at cap
    exact Nat.le_trans low cap
  exact Nat.le_of_mul_le_mul_right both (Nat.pow_pos (Nat.succ_pos _))

end Erdos41.GlobalCubicValue
#print axioms Erdos41.GlobalCubicValue.exact
