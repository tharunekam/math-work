import Init

namespace AdjacentMoments.Quadratic

/-- Read the binary digits as digits in base four. -/
def scatter (n : Nat) : Nat :=
  if h : n = 0 then 0 else n%2 + 4*scatter (n/2)
termination_by n
decreasing_by omega

theorem scatter_zero : scatter 0 = 0 := by rw [scatter]; simp

theorem scatter_step (n : Nat) : scatter n = n%2 + 4*scatter (n/2) := by
  by_cases h : n = 0
  · subst n; simp [scatter_zero]
  · conv => lhs; rw [scatter, dif_neg h]

theorem scatter_low (u a b : Nat) (hb : b < 2^u) :
    scatter (b+2^u*a) = scatter b + 4^u*scatter a := by
  induction u generalizing b with
  | zero =>
    have : b=0 := by simpa using hb
    simp [this,scatter_zero]
  | succ u ih =>
    rw [Nat.pow_succ] at hb
    have hb' : b/2 < 2^u := by omega
    have e : b+2^(u+1)*a = b+2*(2^u*a) := by rw [Nat.pow_succ]; grind
    have bmod : (b+2*(2^u*a))%2=b%2 := by omega
    have bdiv : (b+2*(2^u*a))/2=b/2+2^u*a := by omega
    rw [e,scatter_step (b+2*(2^u*a)),bmod,bdiv,ih _ hb',scatter_step b,Nat.pow_succ]
    grind

theorem scatter_shift (u n t : Nat) :
    ∃ a : Int, (scatter (n+2^u*t) : Int) - (scatter n : Int) = (4^u : Nat)*a := by
  let c := n%2^u
  let d := n/2^u
  have hp : 0 < 2^u := Nat.pow_pos (by decide)
  have hc : c < 2^u := Nat.mod_lt n hp
  have hn : c+2^u*d=n := Nat.mod_add_div n _
  have he : c+2^u*(d+t)=n+2^u*t := by rw [Nat.mul_add,←Nat.add_assoc,hn]
  have hx := scatter_low u (d+t) c hc
  have hy := scatter_low u d c hc
  rw [he] at hx
  rw [hn] at hy
  refine ⟨(scatter (d+t) : Int)-(scatter d : Int),?_⟩
  rw [hx,hy]
  push_cast
  grind

def coeff (n : Nat) : Int :=
  (scatter (3*n) : Int) - 6*(scatter n : Int) - 3*(n : Int)*(n : Int)

theorem pow_four (k : Nat) : (4:Nat)^k = (2^k)*(2^k) := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.pow_succ 2,ih]; grind

/-- If odd masks first differ at index k+2, the second forced coefficient
    first differs at exactly index k+3.  The last factor is explicitly odd. -/
theorem coefficient_shift (k j l : Nat) :
    ∃ a : Int, coeff ((2*j+1)+2^(k+2)*(2*l+1)) - coeff (2*j+1) =
      (2^(k+3) : Nat) * (2*a+1) := by
  let n := 2*j+1
  let t := 2*l+1
  obtain ⟨v, hv⟩ := scatter_shift (k+2) n t
  obtain ⟨w, hw⟩ := scatter_shift (k+2) (3*n) (3*t)
  have he : 3*(n+2^(k+2)*t)=3*n+2^(k+2)*(3*t) := by grind
  have h2 : 2^(k+2)=(4:Nat)*2^k := by rw [Nat.pow_succ,Nat.pow_succ]; grind
  have h3 : 2^(k+3)=(8:Nat)*2^k := by rw [Nat.pow_succ,h2]; grind
  rw [pow_four,h2] at hv hw
  change ∃ a : Int, coeff (n+2^(k+2)*t)-coeff n = (2^(k+3):Nat)*(2*a+1)
  refine ⟨(2^k : Nat)*(w-6*v-3*(t:Int)*(t:Int)) - 6*(j:Int)*l-3*j-3*l-2,?_⟩
  unfold coeff
  rw [he]
  push_cast at *
  simp only [n,t] at *
  push_cast at *
  grind

#print axioms scatter_shift
#print axioms coefficient_shift

theorem coefficient_four_shift (n k : Nat) :
    ∃ a : Int, coeff (n+4*k)-coeff n=8*a := by
  obtain ⟨v,hv⟩ := scatter_shift 2 n k
  obtain ⟨w,hw⟩ := scatter_shift 2 (3*n) (3*k)
  have hn : 3*(n+4*k)=3*n+4*(3*k) := by grind
  change (scatter (n+4*k):Int)-scatter n=16*v at hv
  change (scatter (3*n+4*(3*k)):Int)-scatter (3*n)=16*w at hw
  refine ⟨2*w-12*v-3*(n:Int)*k-6*(k:Int)*k,?_⟩
  unfold coeff
  rw [hn]
  push_cast
  grind

theorem coefficient_second_bit (u v : Nat) :
    ∃ a : Int, coeff (3+4*v)-coeff (1+4*u)=4*(2*a+1) := by
  obtain ⟨a,ha⟩ := coefficient_four_shift 1 u
  obtain ⟨b,hb⟩ := coefficient_four_shift 3 v
  have z := scatter_zero
  have s1 := scatter_step 1
  have s2 := scatter_step 2
  have s3 := scatter_step 3
  have s4 := scatter_step 4
  have s9 := scatter_step 9
  change scatter 1 = 1+4*scatter 0 at s1
  change scatter 2 = 0+4*scatter 1 at s2
  change scatter 3 = 1+4*scatter 1 at s3
  change scatter 4 = 0+4*scatter 2 at s4
  change scatter 9 = 1+4*scatter 4 at s9
  have h1 : coeff 1 = -4 := by
    change (scatter 3:Int)-6*(scatter 1:Int)-3*1*1 = -4
    omega
  have h3 : coeff 3 = 8 := by
    change (scatter 9:Int)-6*(scatter 3:Int)-3*3*3 = 8
    omega
  refine ⟨b-a+1,?_⟩
  omega

#print axioms coefficient_second_bit
end AdjacentMoments.Quadratic
