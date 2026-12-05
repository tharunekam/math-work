import Init

/-!
A uniform upper bound on the distance down to a represented integer in Sun's
restricted four-square problem. All exponents and both free roots are natural.
The finite lists certify multiplicative covers on one interval. Scaling by a
power of four transports those covers to every larger interval.
-/

namespace SunUniformGap

private abbrev W := Nat × Nat
private def val (p : Nat) (w : W) : Nat := 4 ^ w.1 * p ^ w.2
private def mesh (p k top : Nat) (w : W) : List W → Bool
  | [] => decide (k * top ≤ (k+1) * val p w)
  | v :: vs => decide (k * val p v ≤ (k+1) * val p w) && mesh p k top v vs

private theorem between {k y t z s : Nat} (ht : t ≤ y*s)
    (h : k*y ≤ (k+1)*z) : k*t ≤ (k+1)*(z*s) := by
  calc
    k*t ≤ k*(y*s) := Nat.mul_le_mul_left _ ht
    _ = (k*y)*s := (Nat.mul_assoc ..).symm
    _ ≤ ((k+1)*z)*s := Nat.mul_le_mul_right _ h
    _ = _ := Nat.mul_assoc ..

private theorem mesh_sound {p k top t s : Nat} (vs : List W) (w : W)
    (ok : mesh p k top w vs = true) (lo : val p w*s ≤ t) (hi : t < top*s) :
    ∃ v : W, val p v*s ≤ t ∧ k*t ≤ (k+1)*(val p v*s) := by
  induction vs generalizing w with
  | nil =>
    exact ⟨w,lo,between (Nat.le_of_lt hi) (of_decide_eq_true ok)⟩
  | cons v vs ih =>
    have ⟨gap, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : val p v*s ≤ t
    · exact ih v rest h
    · exact ⟨w,lo,between (Nat.le_of_lt (Nat.lt_of_not_ge h)) (of_decide_eq_true gap)⟩

private theorem shell {B : Nat} (hp : 0 < B) (t : Nat) :
    B ≤ t → ∃ k : Nat, B*4^k ≤ t ∧ t < 4*(B*4^k) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro hb
    by_cases prev : B ≤ t
    · obtain ⟨k,lo,hi⟩ := ih prev
      by_cases same : t+1 < 4*(B*4^k)
      · exact ⟨k, by omega, same⟩
      · have he : t+1 = 4*(B*4^k) := by omega
        have hn : B*4^(k+1) = 4*(B*4^k) := by
          rw [Nat.pow_succ]; ac_rfl
        exact ⟨k+1, by omega, by omega⟩
    · exact ⟨0, by simpa using hb, by simp; omega⟩

private def B : Nat := 4^80

private def grid9 : List W := [
  (61,12), (42,24), (23,36), (4,48), (69,7), (50,19),
  (31,31), (12,43), (77,2), (58,14), (39,26), (20,38),
  (1,50), (66,9), (47,21), (28,33), (9,45), (74,4),
  (55,16), (36,28), (17,40), (63,11), (44,23), (25,35),
  (6,47), (71,6), (52,18), (33,30), (14,42), (79,1),
  (60,13), (41,25), (22,37), (3,49), (68,8), (49,20),
  (30,32), (11,44), (76,3), (57,15), (38,27), (19,39),
  (0,51), (65,10), (46,22), (27,34), (8,46), (73,5),
  (54,17), (35,29), (16,41)]

private def grid25 : List W := [
  (15,28), (22,25), (29,22), (36,19), (43,16), (50,13),
  (57,10), (64,7), (71,4), (6,32), (78,1), (13,29),
  (20,26), (27,23), (34,20), (41,17), (48,14), (55,11),
  (62,8), (69,5), (4,33), (76,2), (11,30), (18,27),
  (25,24), (32,21), (39,18), (46,15), (53,12), (60,9),
  (67,6), (2,34), (74,3), (9,31)]

private theorem mesh9 : mesh 9 19 (4*B) (80,0) grid9 = true := by decide +kernel
private theorem mesh25 : mesh 25 19 (4*B) (80,0) grid25 = true := by decide +kernel

private theorem approximate (p : Nat) (grid : List W)
    (ok : mesh p 19 (4*B) (80,0) grid = true) (t : Nat) (ht : 0 < t) :
    ∃ a b : Nat, val p (a,b) ≤ t ∧ (t ≤ B ∨ 20*(t-val p (a,b)) ≤ t) := by
  by_cases small : t ≤ B
  · exact ⟨0,0,by simpa [val] using (show 1 ≤ t by omega),Or.inl small⟩
  · obtain ⟨k,lo,hi⟩ := shell (B := B) (by decide) t (by omega)
    have lo' : val p (80,0) * 4^k ≤ t := by simpa [val,B] using lo
    have hi' : t < (4*B)*4^k := by simpa [Nat.mul_assoc] using hi
    obtain ⟨⟨a,b⟩,h,h'⟩ := mesh_sound grid (80,0) ok lo' hi'
    have eq : val p (a+k,b) = val p (a,b)*4^k := by
      simp only [val,Nat.pow_add]; ac_rfl
    refine ⟨a+k,b,eq ▸ h,Or.inr ?_⟩
    rw [eq]; omega

private theorem split_sqrt (t : Nat) :
    t.sqrt ^ 2 ≤ t ∧ t - t.sqrt ^ 2 ≤ 2*t.sqrt := by
  have lo := Nat.sqrt_le t
  have hi := Nat.lt_succ_sqrt t
  simp only [Nat.succ_mul,Nat.mul_succ] at hi
  rw [Nat.pow_two]; omega

private theorem sqrt_mono {a b : Nat} (h : a ≤ b) : a.sqrt ≤ b.sqrt := by
  by_cases good : a.sqrt ≤ b.sqrt
  · exact good
  · have bad : b.sqrt.succ ≤ a.sqrt := by omega
    have sq := Nat.mul_le_mul bad bad
    have low := Nat.sqrt_le a
    have high := Nat.lt_succ_sqrt b
    omega

private theorem square_offset (p a b : Nat) : (2^a*p^b)^2 = val (p^2) (a,b) := by
  change (2^a*p^b)^2 = 4^a*(p^2)^b
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 2, Nat.pow_mul,
      ← Nat.pow_mul (a := p), Nat.mul_comm b 2, Nat.pow_mul]

/-- For every input n≥2 there are six Sun coordinates and an error e. Either
 e ≤ 4^80 or 400e ≤ 2√(2√n) + 21. All square roots are integer floors. -/
theorem uniform_downward_gap (n : Nat) (hn : 2 ≤ n) :
    ∃ a b c d x y e : Nat,
      n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 + e ∧
      (e ≤ 4^80 ∨ 400*e ≤ 2*(2*n.sqrt).sqrt+21) := by
  let x := (n-2).sqrt
  let r := n-2-x^2
  let y := r.sqrt
  let t := r-y^2+1
  obtain ⟨hx,hxr⟩ := split_sqrt (n-2)
  obtain ⟨hy,hyt⟩ := split_sqrt r
  change x^2 ≤ n-2 at hx
  change r ≤ 2*x at hxr
  change y^2 ≤ r at hy
  have hT : t ≤ 2*y+1 := by simpa [t,y] using Nat.add_le_add_right hyt 1
  obtain ⟨a,b,hA,eA⟩ := approximate 9 grid9 mesh9 t (by simp [t])
  let u := t+1-val 9 (a,b)
  have hu : 0 < u := by dsimp [u]; omega
  obtain ⟨c,d,hC,eC⟩ := approximate 25 grid25 mesh25 u hu
  let e := u-val 25 (c,d)
  have hidentity : n = val 9 (a,b) + val 25 (c,d) + x^2 + y^2 + e := by
    dsimp [e,u,t,r] at *; omega
  have hclosed : e ≤ B ∨ 400*e ≤ 2*y+21 := by
    change t ≤ B ∨ 20*(t-val 9 (a,b)) ≤ t at eA
    change u ≤ B ∨ 20*e ≤ u at eC
    have hApos : 0 < val 9 (a,b) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have heu : e ≤ u := Nat.sub_le ..
    have hut : u ≤ t := by dsimp [u]; omega
    rcases eC with h | h
    · exact Or.inl (Nat.le_trans heu h)
    · rcases eA with hs | hs
      · exact Or.inl (Nat.le_trans heu (Nat.le_trans hut hs))
      · right; dsimp [u] at h; omega
  refine ⟨a,b,c,d,x,y,e,?_,?_⟩
  · simpa only [square_offset] using hidentity
  · have hxmono : x ≤ n.sqrt := sqrt_mono (Nat.sub_le ..)
    have hymono : y ≤ (2*n.sqrt).sqrt := sqrt_mono (Nat.le_trans hxr (by omega))
    rcases hclosed with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

end SunUniformGap

#print axioms SunUniformGap.uniform_downward_gap
