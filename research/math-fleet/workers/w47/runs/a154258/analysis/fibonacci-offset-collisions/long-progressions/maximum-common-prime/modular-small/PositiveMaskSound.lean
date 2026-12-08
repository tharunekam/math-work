import PositiveMaskData

set_option maxHeartbeats 0
set_option exponentiation.threshold 60000
set_option maxRecDepth 200000

namespace A154258.MaximumCommonPrime.Positive

private theorem inverted : ∀ k : Fin 6, ((k.val+1)*inverse (k.val+1))%50849=1 := by decide +kernel

private theorem product_coordinate (x d k : Nat) (lo : 0<k) (hi : k≤6) :
    ((x+k*d)*inverse k)%50849 = ((x*inverse k)%50849+d%50849)%50849 := by
  have inv := inverted ⟨k-1,by omega⟩
  change ((k-1+1)*inverse (k-1+1))%50849=1 at inv
  rw [show k-1+1=k by omega] at inv
  have mult : (d*(k*inverse k))%50849=d%50849 := by
    rw [Nat.mul_mod,inv,Nat.mul_one,Nat.mod_mod]
  rw [Nat.add_mul,show k*d*inverse k=d*(k*inverse k) by ac_rfl,Nat.add_mod,mult]

private theorem installed_at {x k : Nat} (h : installed x = true) (lo : 0<k) (hi : k≤6) :
    simBit k x = true := by
  have req := (List.all_eq_true.mp h) (k-1) (List.mem_range.mpr (by omega))
  change simBit (k-1+1) x = true at req
  rwa [show k-1+1=k by omega] at req

private theorem at_window {x d k : Nat}
    (lo : 0<k) (hi : k≤6) (h : installed (x+k*d) = true) :
    (wheelWindow k x).testBit (d%50849) = true := by
  have bits := installed_at h lo hi
  simp only [simBit,Bool.and_eq_true] at bits
  rw [product_coordinate x d k lo hi] at bits
  let a := (x*inverse k)%50849
  let b := d%50849
  have ha : a < 50849 := Nat.mod_lt _ (by decide)
  have hb : b < 50849 := Nat.mod_lt _ (by decide)
  change (wheel k).testBit ((a+b)%50849)=true ∧ (wheel k).testBit ((a+b)%50849+50849)=true at bits
  change (wheel k >>> a).testBit b = true
  rw [Nat.testBit_shiftRight]
  have eq : a+b=(a+b)%50849 ∨ a+b=(a+b)%50849+50849 := by omega
  rcases eq with h|h
  · rw [h]
    exact bits.1
  · rw [h]
    exact bits.2

private theorem unpack {x : Nat} (h : physical x = true) :
    installed x = true ∧ x∈bucket (x%50849) ∧ windows x=(1 ||| 2^(extra (x%50849))) ∧
    far x 0 = true ∧ far x (extra (x%50849)) = true := by
  simpa only [physical,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,and_assoc] using h

set_option exponentiation.threshold 60000 in
private theorem mask_eq : limitMask=2^50849-1 := by decide +kernel

theorem no_physical_seven {x d : Nat} (pos : 0<d) (bound : d≤30000000)
    (rows : ∀ h : Fin 7, physical (x+h.val*d)=true) : False := by
  have s (k : Nat) (lo : 0<k) (hi : k≤6) :
      (wheelWindow k x).testBit (d%50849)=true :=
    at_window lo hi (unpack (rows ⟨k,by omega⟩)).1
  have low : limitMask.testBit (d%50849)=true := by
    rw [mask_eq,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  have allBits : (windows x).testBit (d%50849)=true := by
    simp only [windows,Nat.testBit_and,low,s 1 (by decide) (by decide),s 2 (by decide) (by decide),
      s 3 (by decide) (by decide),s 4 (by decide) (by decide),s 5 (by decide) (by decide),
      s 6 (by decide) (by decide),Bool.and_self]
  have at0 := unpack (x:=x) (by simpa using rows 0)
  have at1 := unpack (x:=x+d) (by simpa using rows 1)
  rw [at0.2.2.1,Nat.testBit_or,Bool.or_eq_true] at allBits
  have exclude (r : Nat) (eq : d%50849=r) (outside : far x r = true) : False := by
    have tag : (x+d)%50849=(x+r)%50849 := by
      rw [←eq,Nat.add_mod_mod]
    have member := at1.2.1
    rw [tag] at member
    have sep := (List.all_eq_true.mp outside) (x+d) member
    simp only [Bool.or_eq_true,decide_eq_true_eq] at sep
    omega
  rcases allBits with a|a
  · exact exclude 0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp a) at0.2.2.2.1
  · rw [Nat.testBit_two_pow,decide_eq_true_eq] at a
    exact exclude _ a.symm at0.2.2.2.2

#print axioms no_physical_seven

end A154258.MaximumCommonPrime.Positive
