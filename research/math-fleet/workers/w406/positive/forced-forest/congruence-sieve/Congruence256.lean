import Init

/-! A 128-bit subset-product sieve for the special prime congruence in
TheBarLab's registered finite Erdős 1052 recurrence. Each unit modulo 256
is ±5^a for a modulo 64. Multiplication rotates the two 64-bit masks
and exchanges them when the sign is negative. -/

namespace MathFleet.W406.Congruence256

private abbrev Group := Bool × Fin 64
private abbrev Mask := BitVec 64 × BitVec 64
private def residue (x : Nat) : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩

private def code (r : Fin 256) : Group :=
  let packed := (0x808e08a8c577a4b85f68e84a7d88f02ec92fcf63aca8fe296f446990e0cf89aec96fb4989ee9ee4e7598d06e4a2dc37bbc883faa6d4861a0c00f0aaccd6784f8de6aec426da8b0afcb2bc7738ce87f2b6b4c79b0a04e8baac17f94d81febea4665b890ef4829cb6b9cc8bea869407180 >>> (7*(r.val/2)))%128
  (decide (64 ≤ packed),⟨packed%64,Nat.mod_lt _ (by decide)⟩)

private def combine (c t : Group) : Group := (c.1.xor t.1,c.2+t.2)
private def oddResidue (i : Fin 128) : Fin 256 := ⟨2*i.val+1,by omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private noncomputable def multiplicationTable : PLift
    (∀ i j : Fin 128, code (oddResidue i * oddResidue j) =
      combine (code (oddResidue i)) (code (oddResidue j))) :=
  ⟨by decide +kernel⟩

private theorem represented (r : Fin 256) (h : r.val%2=1) :
    ∃ i : Fin 128, oddResidue i = r := by
  exact ⟨⟨r.val/2,by omega⟩,Fin.ext (by change 2*(r.val/2)+1 = r.val; omega)⟩

private def has (s : Mask) (t : Group) :=
  (if t.1 then s.2 else s.1).getLsbD t.2.val

private def unite (a b : Mask) : Mask := (a.1 ||| b.1, a.2 ||| b.2)

private def shift (s : Mask) (c : Group) : Mask :=
  if c.1 then (s.2.rotateLeft c.2.val,s.1.rotateLeft c.2.val)
  else (s.1.rotateLeft c.2.val,s.2.rotateLeft c.2.val)

private def extend (r : Fin 256) (s : Mask) : Mask :=
  if r.val%2=1 then unite s (shift s (code r)) else s

private def mask : List Nat → Mask
  | [] => (1,0)
  | f::xs => extend (residue f) (mask xs)

def avoids (xs : List Nat) := !(has (mask xs) (code 171))

private theorem union_has (a b : Mask) (t : Group) :
    has (unite a b) t = (has a t || has b t) := by
  rcases t with ⟨s,i⟩
  cases s <;> exact BitVec.getLsbD_or

private theorem rot (s : BitVec 64) (a i : Fin 64) :
    (s.rotateLeft a.val).getLsbD (a+i).val = s.getLsbD i.val := by
  rw [BitVec.getLsbD_rotateLeft_of_le a.isLt]
  by_cases h : a.val+i.val < 64
  · have eq : (a+i).val = a.val+i.val := Nat.mod_eq_of_lt h
    rw [eq]
    simp [show ¬ a.val+i.val < a.val by omega,h,show a.val+i.val-a.val=i.val by omega]
  · have eq : (a+i).val = a.val+i.val-64 := by change (a.val+i.val)%64=_; omega
    rw [eq]
    simp [show a.val+i.val-64 < a.val by omega,show 64-a.val+(a.val+i.val-64)=i.val by omega]

private theorem shifted (s : Mask) (c t : Group) :
    has (shift s c) (combine c t) = has s t := by
  rcases c with ⟨p,a⟩
  rcases t with ⟨q,i⟩
  cases p <;> cases q <;> exact rot _ a i

private theorem keep_member (r : Fin 256) (s : Mask) (t : Fin 256)
    (h : has s (code t) = true) : has (extend r s) (code t) = true := by
  unfold extend
  split
  · rw [union_has]
    simp [h]
  · exact h

private theorem keep_product {r t : Fin 256} {s : Mask}
    (hr : r.val%2=1) (ht : t.val%2=1) (hm : has s (code t) = true) :
    has (extend r s) (code (r*t)) = true := by
  have eq : code (r*t) = combine (code r) (code t) := by
    obtain ⟨i,hi⟩ := represented r hr
    obtain ⟨j,hj⟩ := represented t ht
    simpa only [hi,hj] using multiplicationTable.down i j
  rw [extend,if_pos hr,union_has,eq,shifted]
  simp [hm]

private theorem residue_mul (a b : Nat) : residue (a*b) = residue a * residue b :=
  Fin.ext (Nat.mul_mod a b 256)


private theorem mask_sublist {ys xs : List Nat} (sub : ys.Sublist xs) :
    ys.prod%2 = 1 → has (mask xs) (code (residue ys.prod)) = true := by
  induction sub with
  | slnil => decide +kernel
  | cons f _ ih =>
    intro odd
    exact keep_member (residue f) _ _ (ih odd)
  | @cons_cons ys xs f sub ih =>
    intro odd
    change (f*ys.prod)%2=1 at odd
    have fo : f%2=1 := by
      by_cases hz : f%2=0
      · rw [Nat.mul_mod f ys.prod 2,hz,Nat.zero_mul] at odd
        contradiction
      · omega
    have po : ys.prod%2=1 := by
      by_cases hz : ys.prod%2=0
      · rw [Nat.mul_mod f ys.prod 2,hz,Nat.mul_zero] at odd
        contradiction
      · omega
    change has (extend (residue f) (mask xs)) (code (residue (f*ys.prod))) = true
    rw [residue_mul]
    apply keep_product
    · change (f%256)%2 = 1
      omega
    · change (ys.prod%256)%2 = 1
      omega
    · exact ih po

theorem sublist_sound {xs ys : List Nat} (ok : avoids xs = true) (sub : ys.Sublist xs) :
    (6*ys.prod-1)%2097152 ≠ 1 := by
  intro hm
  have mod256 : ys.prod%256 = 171 := by omega
  have odd : ys.prod%2 = 1 := by omega
  have h := mask_sublist sub odd
  have hit : residue ys.prod = 171 := Fin.ext mod256
  rw [hit] at h
  simp [avoids,h] at ok

end MathFleet.W406.Congruence256

#print axioms MathFleet.W406.Congruence256.sublist_sound

