module
prelude
public import QuarterGridDefinitions

@[expose] public section
namespace Erdos41.QuarterGeometricScalar
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1000000
private def anchor (d : Nat) : Nat :=
  if d<2 then 0 else
  if d<4 then 2 else
  if d<6 then 4 else
  if d<8 then 6 else
  if d<10 then 8 else
  if d<12 then 10 else
  if d<15 then 12 else
  if d<17 then 15 else
  if d<20 then 17 else
  if d<22 then 20 else
  if d<25 then 22 else
  if d<28 then 25 else
  if d<31 then 28 else
  if d<34 then 31 else
  if d<37 then 34 else
  if d<41 then 37 else
  if d<44 then 41 else
  if d<48 then 44 else
  if d<53 then 48 else
  if d<57 then 53 else
  if d<62 then 57 else
  if d<68 then 62 else
  if d<74 then 68 else
  if d<81 then 74 else
  if d<89 then 81 else
  if d<99 then 89 else
  if d<112 then 99 else
  if d<130 then 112 else
  if d<160 then 130 else 160

private def starts : List Nat := [0,2,4,6,8,10,12,15,17,20,22,25,28,31,34,37,41,44,48,53,57,62,68,74,81,89,99,112,130,160]

private theorem startAudit : (starts.all fun k => decide
    (B^(12*shift k)*(A^(12*k)+B^(12*k))≤A^(12*(shift k+k))))=true := by decide +kernel

private theorem indexAudit : ((List.range 161).all fun d => decide
    (anchor d∈starts ∧ anchor d≤d ∧ shift (anchor d)=shift d ∧
     4*d+6*shift d≤E ∧ 2*d+6*shift d≤E ∧ d+shift d<J))=true := by decide +kernel

private theorem indexData (d : Nat) (hd : d≤M) :
    anchor d∈starts ∧ anchor d≤d ∧ shift (anchor d)=shift d ∧
    4*d+6*shift d≤E ∧ 2*d+6*shift d≤E ∧ d+shift d<J := by
  by_cases small : d<161
  · exact of_decide_eq_true (List.all_eq_true.mp indexAudit d (List.mem_range.mpr small))
  · have h2 : ¬d<2 := by omega
    have h4 : ¬d<4 := by omega
    have h6 : ¬d<6 := by omega
    have h8 : ¬d<8 := by omega
    have h10 : ¬d<10 := by omega
    have h12 : ¬d<12 := by omega
    have h15 : ¬d<15 := by omega
    have h17 : ¬d<17 := by omega
    have h20 : ¬d<20 := by omega
    have h22 : ¬d<22 := by omega
    have h25 : ¬d<25 := by omega
    have h28 : ¬d<28 := by omega
    have h31 : ¬d<31 := by omega
    have h34 : ¬d<34 := by omega
    have h37 : ¬d<37 := by omega
    have h41 : ¬d<41 := by omega
    have h44 : ¬d<44 := by omega
    have h48 : ¬d<48 := by omega
    have h53 : ¬d<53 := by omega
    have h57 : ¬d<57 := by omega
    have h62 : ¬d<62 := by omega
    have h68 : ¬d<68 := by omega
    have h74 : ¬d<74 := by omega
    have h81 : ¬d<81 := by omega
    have h89 : ¬d<89 := by omega
    have h99 : ¬d<99 := by omega
    have h112 : ¬d<112 := by omega
    have h130 : ¬d<130 := by omega
    have h160 : ¬d<160 := by omega
    have ha : anchor d=160 := by unfold anchor; rw [if_neg h2,if_neg h4,if_neg h6,if_neg h8,if_neg h10,if_neg h12,if_neg h15,if_neg h17,if_neg h20,if_neg h22,if_neg h25,if_neg h28,if_neg h31,if_neg h34,if_neg h37,if_neg h41,if_neg h44,if_neg h48,if_neg h53,if_neg h57,if_neg h62,if_neg h68,if_neg h74,if_neg h81,if_neg h89,if_neg h99,if_neg h112,if_neg h130,if_neg h160]
    have hs : shift d=1 := by unfold shift; rw [if_neg h2,if_neg h4,if_neg h6,if_neg h8,if_neg h10,if_neg h12,if_neg h15,if_neg h17,if_neg h20,if_neg h22,if_neg h25,if_neg h28,if_neg h31,if_neg h34,if_neg h37,if_neg h41,if_neg h44,if_neg h48,if_neg h53,if_neg h57,if_neg h62,if_neg h68,if_neg h74,if_neg h81,if_neg h89,if_neg h99,if_neg h112,if_neg h130,if_neg h160]
    rw [ha,hs]
    change d≤2000 at hd
    exact ⟨by decide,by omega,by decide,by unfold E; omega,by unfold E; omega,by unfold J; omega⟩

private theorem extend_start (s k d : Nat) (before : k≤d)
    (base : B^(12*s)*(A^(12*k)+B^(12*k))≤A^(12*(s+k))) :
    B^(12*s)*(A^(12*d)+B^(12*d))≤A^(12*(s+d)) := by
  let h := 12*(d-k)
  have ek : 12*d=12*k+h := by unfold h; omega
  have es : 12*(s+d)=12*(s+k)+h := by unfold h; omega
  have ratio : B^h≤A^h := Nat.pow_le_pow_left (by decide : B≤A) h
  calc B^(12*s)*(A^(12*d)+B^(12*d))
       = B^(12*s)*(A^(12*k)*A^h+B^(12*k)*B^h) := by rw [ek,Nat.pow_add,Nat.pow_add]
       _ ≤ B^(12*s)*((A^(12*k)+B^(12*k))*A^h) := by
           rw [Nat.add_mul]
           exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ ratio) _)
       _ = (B^(12*s)*(A^(12*k)+B^(12*k)))*A^h := (Nat.mul_assoc _ _ _).symm
       _ ≤ A^(12*(s+k))*A^h := Nat.mul_le_mul_right _ base
       _ = A^(12*(s+d)) := by rw [es,Nat.pow_add]

theorem safe_of_le (d : Nat) (hd : d≤M) :
    B^(12*shift d)*(A^(12*d)+B^(12*d))≤A^(12*(shift d+d)) ∧
    4*d+6*shift d≤E ∧ 2*d+6*shift d≤E ∧ d+shift d<J := by
  obtain ⟨member,earlier,same,bounds⟩ := indexData d hd
  have first := of_decide_eq_true (List.all_eq_true.mp startAudit (anchor d) member)
  rw [same] at first
  exact ⟨extend_start _ _ _ earlier first,bounds⟩

theorem safe_all : ((List.range (M+1)).all safe)=true := by
  apply List.all_eq_true.mpr
  intro d hd
  exact decide_eq_true (safe_of_le d (by have := List.mem_range.mp hd; omega))

end Erdos41.QuarterGeometricScalar
#print axioms Erdos41.QuarterGeometricScalar.safe_all
#print axioms Erdos41.QuarterGeometricScalar.safe_of_le
