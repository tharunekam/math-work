import SierpinskiSharpCardinalityDualData

namespace SierpinskiSharpCardinalityDual

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem admissible : areAdmissible points=true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem registered_admissible : areAdmissible registeredPoints=true := by decide +kernel

set_option maxRecDepth 20000 in
theorem total : mass 1 points=483627 ∧ mass (10^15) registeredPoints=521249 := by decide +kernel

private theorem mass_le (xs : List WeightedPoint) (bank : Finset Triple) (lo : Nat)
    (covered : ∀ row ∈ xs, lo < row.1 →
      ∃ t ∈ bank, 5*t.1*t.2.1 ∣ row.1+t.2.2) :
    mass lo xs ≤ ∑ t ∈ bank, load xs (5*t.1*t.2.1) t.2.2 := by
  classical
  induction xs with
  | nil => simp [mass,load]
  | cons row rest ih =>
    have tail := ih (fun a ha h => covered a (List.mem_cons_of_mem _ ha) h)
    have head : (if lo < row.1 then row.2 else 0) ≤
        ∑ t ∈ bank, if 5*t.1*t.2.1 ∣ row.1+t.2.2 then row.2 else 0 := by
      by_cases hl : lo < row.1
      · obtain ⟨t,ht,hit⟩ := covered row (by simp) hl
        rw [if_pos hl]
        calc
          row.2 = (if 5*t.1*t.2.1 ∣ row.1+t.2.2 then row.2 else 0) := by rw [if_pos hit]
          _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
      · simp [hl]
    change (if lo < row.1 then row.2 else 0)+mass lo rest ≤
      ∑ t ∈ bank, ((if 5*t.1*t.2.1 ∣ row.1+t.2.2 then row.2 else 0)+load rest (5*t.1*t.2.1) t.2.2)
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add head tail

private theorem load_residue (xs : List WeightedPoint) (m f : Nat) :
    load xs m f = load xs m (f%m) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have same : m ∣ a.1+f ↔ m ∣ a.1+f%m := by
      have congruence : Nat.ModEq m f (f%m) := by
        change f%m=(f%m)%m
        rw [Nat.mod_mod]
      exact (congruence.add_left a.1).dvd_iff (dvd_refl _)
    simp only [load,List.map_cons,List.sum_cons] at ih ⊢
    simp only [same, ih]

private theorem incompatible (xs : List WeightedPoint) (validRows : areAdmissible xs=true) {m r : Nat} (bad : (1+r)%Nat.gcd m 278460 ≠ 0) :
    load xs m r = 0 := by
  have empty (row : WeightedPoint) (hm : row ∈ xs) : ¬m ∣ row.1+r := by
    intro hit
    have entry := Bool.and_eq_true_iff.mp (List.all_eq_true.mp validRows row hm)
    obtain ⟨_,_,base⟩ := of_decide_eq_true entry.1
    have same : Nat.ModEq 278460 row.1 1 := by
      change row.1%278460=1%278460
      simpa using base
    have reduced := same.of_dvd (Nat.gcd_dvd_right m 278460)
    have divides := dvd_trans (Nat.gcd_dvd_left m 278460) hit
    exact bad (Nat.mod_eq_zero_of_dvd (((reduced.add_right r).dvd_iff (dvd_refl _)).mp divides))
  have zeroEach (ys : List WeightedPoint) (subset : ∀ x ∈ ys, x ∈ xs) : load ys m r=0 := by
    induction ys with
    | nil => rfl
    | cons a xs ih =>
      have miss := empty a (subset a (by simp))
      have tail := ih (fun x hx => subset x (List.mem_cons_of_mem _ hx))
      simpa only [load,List.map_cons,List.sum_cons,if_neg miss,Nat.zero_add] using tail
  exact zeroEach xs (fun _ h => h)

theorem bounded_sound {xs : List WeightedPoint} {limit w f : Nat} (validRows : areAdmissible xs=true) (check : weightCheck xs limit w=true) (h : bounded w f=true) : load xs (5*w) f≤limit := by
  rw [load_residue xs (5*w) f]
  by_cases ok : (1+f%(5*w))%Nat.gcd (5*w) 278460=0
  · have mem : f%(5*w) ∈ classes w := by simpa [bounded,ok] using h
    exact of_decide_eq_true (List.all_eq_true.mp check _ mem)
  · rw [incompatible xs validRows ok]
    exact Nat.zero_le _

theorem width_sound {xs : List WeightedPoint} {limit a d f : Nat}
    (validRows : areAdmissible xs=true)
    (project : ∀ w, classCheck w=true → weightCheck xs limit w=true) (ha : 0 < a) (hd : 0 < d)
    (factor : f ∣ 5*a^2*d+1) (tested : widthCheck (a*d)=true) :
    load xs (5*a*d) f ≤ limit := by
  let w := a*d
  let N := 5*a*w+1
  have eqN : N=5*a^2*d+1 := by dsimp [N,w]; ring
  have apos : a ≤ w := by
    simpa [w] using Nat.mul_le_mul_left a (show 1≤d by omega)
  have ad : a ∣ w := ⟨d,rfl⟩
  have parts := Bool.and_eq_true_iff.mp tested
  have ok := List.all_eq_true.mp parts.2 a (List.mem_range.mpr (by omega))
  change (if 0 < a ∧ a ∣ w then factorCheck w a else true)=true at ok
  rw [if_pos ⟨ha,ad⟩] at ok
  obtain ⟨g,hg⟩ : f ∣ N := by rw [eqN]; exact factor
  have pos : 0 < N := by dsimp [N]; omega
  have fp : 0 < f := by by_contra! z; have : f=0 := by omega; simp [this] at hg; omega
  have gp : 0 < g := by by_contra! z; have : g=0 := by omega; simp [this] at hg; omega
  have rows (v : Nat) (vp : 0 < v) (dv : v ∣ N) (small : v≤N.sqrt) :
      bounded w v=true ∧ bounded w (N/v)=true := by
    have cell := List.all_eq_true.mp ok v (List.mem_range.mpr (by omega))
    change (if 0 < v ∧ v ∣ N then bounded w v && bounded w (N/v) else true)=true at cell
    rw [if_pos ⟨vp,dv⟩] at cell
    exact Bool.and_eq_true_iff.mp cell
  have pass : bounded w f=true := by
    rcases Nat.le_sqrt_of_eq_mul hg with first | second
    · exact (rows f fp ⟨g,hg⟩ first).1
    · have gr : g ∣ N := ⟨f,by rw [hg,Nat.mul_comm]⟩
      have bnd := (rows g gp gr second).2
      have quotient : N/g=f := by rw [hg,Nat.mul_div_cancel _ gp]
      rwa [quotient] at bnd
  simpa only [w,Nat.mul_assoc] using bounded_sound validRows (project _ parts.1) pass

theorem lower_from_checks {xs : List WeightedPoint} {limit : Nat} (validRows : areAdmissible xs=true)
    (project : ∀ w, classCheck w=true → weightCheck xs limit w=true)
    (allWidths : ∀ w, 0 < w → w≤2369 → widthCheck w=true)
    (bank : Finset Triple) (valid : ∀ t ∈ bank,
      0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧ 5*t.1*t.2.1≤11845)
    (lo : Nat) (cover : ∀ p, lo < p → p≤10^17 → p%278460=1 → passes p=true →
      ∃ t ∈ bank, 5*t.1*t.2.1 ∣ p+t.2.2) :
    mass lo xs ≤ bank.card*limit := by
  classical
  have whole := mass_le xs bank lo (by
    intro row mem above
    have entry := Bool.and_eq_true_iff.mp (List.all_eq_true.mp validRows row mem)
    obtain ⟨_,upper,base⟩ := of_decide_eq_true entry.1
    exact cover row.1 above upper base entry.2)
  calc
    mass lo xs ≤ ∑ t ∈ bank, load xs (5*t.1*t.2.1) t.2.2 := whole
    _ ≤ ∑ _t ∈ bank, limit := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨ha,hd,hf,hw⟩ := valid t ht
      rw [Nat.mul_assoc] at hw
      exact width_sound validRows project ha hd hf (allWidths _ (Nat.mul_pos ha hd) (by omega))
    _ = bank.card*limit := by simp

#print axioms lower_from_checks
#print axioms bounded_sound
#print axioms width_sound
#print axioms total

end SierpinskiSharpCardinalityDual
