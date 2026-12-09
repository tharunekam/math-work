import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import SierpinskiFamilyObstruction

/-! Width lower bounds along primes for which we construct an actual ordered solution. -/
namespace SierpinskiSolvedEscape

/-- Original ordered-certificate algebra, from the accepted stock source
4ad8376080b3ef3fe8676209c38dd35a551238f7. -/
theorem ordered_certificate {p a d f e v : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hf : 0 < f) (hfit : p+f = 5*a*d*v) (hfac : f*e = 5*a^2*d+1)
    (hlarge : 10*a^2*d < p) (hoff : f ≤ 2*p) :
    let h := v*e-a
    let X := a*v*d
    let Y := h*v*d
    let Z := a*h*d*p
    0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z) := by
  let h := v*e-a
  let X := a*v*d
  let Y := h*v*d
  let Z := a*h*d*p
  change 0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z)
  have he : 0<e := by
    by_contra! he
    have ez : e=0 := by omega
    simp [ez] at hfac
  have hva : 2*a < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (5*a*d) bad
    nlinarith only [cmp,hfit,hlarge,Nat.zero_le f]
  have hv : 0<v := by omega
  have grow : v ≤ v*e := by
    simpa using Nat.mul_le_mul_left v (show 1 ≤ e by omega)
  have add : h+a=v*e := Nat.sub_add_cancel (by omega)
  have hha : a<h := by omega
  have hpos : 0<h := by omega
  have hX : 5*X=p+f := by dsimp [X]; nlinarith only [hfit]
  have one : 1 ≤ a*d := Nat.mul_pos ha hd
  have modulus : 5 ≤ 5*a*d := by nlinarith only [one]
  have c := Nat.mul_le_mul_right v modulus
  have small : v<p := by omega
  have cap : p ≤ a*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤a by omega)
  have weight : f*h=v+p*a := by
    have s := congrArg (fun n : ℕ => n*a) hfit
    have t := congrArg (fun n : ℕ => n*v) hfac
    have u := congrArg (fun n : ℕ => f*n) add
    nlinarith only [s,t,u]
  refine ⟨by dsimp [X]; positivity, ?_, ?_, by omega, by omega, by omega,
    ⟨a*d, by dsimp [X]; ring⟩, ⟨v*d, by dsimp [X]; ring⟩, weight.symm, ?_⟩
  · have cmp := Nat.mul_lt_mul_of_pos_right hha (Nat.mul_pos hv hd)
    simpa only [X,Y,Nat.mul_assoc] using cmp
  · have cmp := Nat.mul_lt_mul_of_pos_right (small.trans_le cap) (Nat.mul_pos hpos hd)
    simpa only [Y,Z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cmp
  · calc
      5*X*Y*Z = (p+f)*(Y*Z) := by rw [←hX]; ring
      _ = p*(Y*Z)+(f*h)*(a*h*v*d^2*p) := by dsimp [Y,Z]; ring
      _ = p*(X*Y+X*Z+Y*Z) := by rw [weight]; dsimp [X,Y,Z]; ring

def Ordered (p : Nat) : Prop :=
  ∃ x y z u w : Nat, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
    p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w

def AllWider (B p : Nat) : Prop :=
  ∀ a d f : Nat, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f → B<5*a*d

private theorem unit_survivor {B p : Nat} (large : 278460≤B)
    (cong : Nat.ModEq (Nat.lcmUpto B) p 1) :
    p%278460=1 ∧ SierpinskiFamilyObstruction.masks.all (fun t => t.2.testBit (p%t.1))=true ∧
      AllWider B p := by
  have localEq (n : Nat) (pos : 0<n) (short : n≤B) : Nat.ModEq n p 1 := by
    apply cong.of_dvd
    change n ∣ (Finset.Icc 1 B).lcm id
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pos,short⟩)
  have rem (n : Nat) (pos : 1<n) (short : n≤B) : p%n=1 := by
    have eqn : p%n=1%n := localEq n (by omega) short
    rwa [Nat.mod_eq_of_lt pos] at eqn
  refine ⟨rem _ (by decide) large,?_,?_⟩
  · have mark : SierpinskiFamilyObstruction.masks.all
        (fun t => decide (1<t.1 ∧ t.1≤127) && t.2.testBit 1)=true := by decide +kernel
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨bits,atOne⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp mark t ht)
    obtain ⟨pos,short⟩ := of_decide_eq_true bits
    rwa [rem t.1 pos (by omega)]
  · intro a d f ha hd factor hit
    by_contra! short
    have eqn := localEq (5*a*d) (by positivity) short
    exact SierpinskiFamilyObstruction.unit_obstruction ha hd factor
      (((eqn.add_right f).dvd_iff (dvd_refl _)).mp hit)

private def scale (s : Nat) := 4*s+7
private def num (s : Nat) := (s+2)*(20*s+15)+1

private theorem num_one (s : Nat) : Nat.ModEq (s+2) (num s) 1 := by
  change ((s+2)*(20*s+15)+1)%(s+2)=1%(s+2)
  rw [Nat.mul_add_mod_self_left]

private theorem num_four (s : Nat) : num s+4=(5*scale s)*(s+1) := by
  dsimp [num,scale]
  ring

private theorem num_coprime (s : Nat) : (num s).Coprime ((s+2)*(5*scale s)) := by
  apply Nat.coprime_of_dvd
  intro q prime divides common
  obtain left | right := prime.dvd_mul.mp common
  · have unit : q ∣ 1 := (((num_one s).of_dvd left).dvd_iff (dvd_refl _)).mp divides
    exact prime.ne_one (Nat.eq_one_of_dvd_one unit)
  · have dfour : q ∣ 4 := by
      apply (Nat.dvd_add_right divides).mp
      rw [num_four]
      exact dvd_mul_of_dvd_left right _
    have qtwo : q ∣ 2 := (prime.dvd_mul.mp (show q ∣ 2*2 from dfour)).elim id id
    have isTwo := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp qtwo
    subst q
    dsimp [scale] at right
    omega

private theorem ordered_of_four {p s : Nat} (hit : 5*scale s ∣ p+4)
    (large : 10*scale s < p) : Ordered p := by
  obtain ⟨v,hv⟩ := hit
  have dpos : 0<scale s := by dsimp [scale]; omega
  have productEq : 4*(5*s+9)=5*1^2*scale s+1 := by dsimp [scale]; ring
  have proof := ordered_certificate (p:=p) (a:=1) (d:=scale s) (f:=4) (e:=5*s+9) (v:=v)
    (by decide) dpos (by decide) (by simpa using hv) productEq
    (by simpa using large) (by omega)
  obtain ⟨pos,xy,yz,below,above,offset,first,second,weight,equation⟩ := proof
  refine ⟨_,_,_,v,1,pos,xy,yz,equation,below,above,first,second,?_⟩
  rw [offset]
  exact ⟨v*(5*s+9)-1,weight⟩

private theorem lcm_at_least (B : Nat) (pos : 0<B) : B≤Nat.lcmUpto B := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos B)
  change B ∣ (Finset.Icc 1 B).lcm id
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pos,le_refl B⟩)

/-- The same new family off the unit class fits arbitrarily large primes, while all
families of width at most B still miss those primes. -/
theorem unbounded_solved_primes (B : Nat) (large : 278460≤B) :
    ∃ d : Nat, 0<d ∧ 4 ∣ 5*d+1 ∧ ∀ threshold : Nat, ∃ p : Nat,
      threshold<p ∧ p.Prime ∧ p%278460=1 ∧
      SierpinskiFamilyObstruction.masks.all (fun t => t.2.testBit (p%t.1))=true ∧
      5*d ∣ p+4 ∧ Ordered p ∧ AllWider B p := by
  let M := Nat.lcmUpto B
  let s := M-2
  have bound : B≤M := lcm_at_least B (by omega)
  have eqM : s+2=M := by dsimp [s]; omega
  refine ⟨scale s,by dsimp [scale]; omega,⟨5*s+9,by dsimp [scale]; ring⟩,?_⟩
  intro threshold
  have positive : 0<(s+2)*(5*scale s) := by dsimp [scale]; positivity
  obtain ⟨p,above,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max threshold (10*scale s))
    positive.ne' (num_coprime s)
  have base : Nat.ModEq (Nat.lcmUpto B) p 1 := by
    change Nat.ModEq M p 1
    rw [←eqM]
    exact (cong.of_dvd (Nat.dvd_mul_right _ _)).trans (num_one s)
  have reduced := (cong.of_dvd (Nat.dvd_mul_left (5*scale s) (s+2))).add_right 4
  have hit : 5*scale s ∣ p+4 := (reduced.dvd_iff (dvd_refl _)).mpr ⟨s+1,num_four s⟩
  obtain ⟨modulus,masks,widths⟩ := unit_survivor large base
  exact ⟨p,lt_of_le_of_lt (le_max_left _ _) above,prime,modulus,masks,hit,
    ordered_of_four hit (lt_of_le_of_lt (le_max_right _ _) above),widths⟩

/-- Explicit solved integers, without imposing primality, give a logarithmic
width obstruction with a direct Chebyshev constant. -/
theorem explicit_logarithmic_obstruction (B : Nat) (large : 278460≤B) :
    ∃ p : Nat, B<p ∧ p%278460=1 ∧
      SierpinskiFamilyObstruction.masks.all (fun t => t.2.testBit (p%t.1))=true ∧
      Ordered p ∧ AllWider B p ∧ Real.log p ≤ Real.log 20+2*(Real.log 4+4)*B := by
  let M := Nat.lcmUpto B
  let s := M-2
  have big : B≤M := lcm_at_least B (by omega)
  have eqM : s+2=M := by dsimp [s]; omega
  have own : Nat.ModEq M (num s) 1 := by rw [←eqM]; exact num_one s
  obtain ⟨base,masks,widths⟩ := unit_survivor large own
  have grow : M<num s := by
    rw [←eqM]
    dsimp [num]
    nlinarith
  have psize : 10*scale s<num s := by
    have hs : 20≤s := by omega
    dsimp [scale,num]
    nlinarith only [Nat.mul_le_mul hs hs,hs]
  have use : 5*scale s ∣ num s+4 := ⟨s+1,num_four s⟩
  refine ⟨num s,lt_of_le_of_lt big grow,base,masks,ordered_of_four use psize,widths,?_⟩
  have cap : num s ≤ 20*M^2 := by rw [←eqM]; dsimp [num]; nlinarith
  have realCap : (num s : ℝ)≤20*(M:ℝ)^2 := by exact_mod_cast cap
  have pos : 0<(num s : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt grow
  have mpos : 0<(M:ℝ) := by exact_mod_cast Nat.lcmUpto_pos B
  have lg := Real.log_le_log pos realCap
  rw [Real.log_mul (by norm_num : (20:ℝ)≠0) (pow_pos mpos 2).ne',Real.log_pow] at lg
  have cheb := Chebyshev.psi_le_const_mul_self (by positivity : 0≤(B:ℝ))
  rw [Chebyshev.psi_eq_log_lcmUpto] at cheb
  change Real.log (M:ℝ)≤(Real.log 4+4)*(B:ℝ) at cheb
  linarith

#print axioms unbounded_solved_primes
#print axioms explicit_logarithmic_obstruction
end SierpinskiSolvedEscape
