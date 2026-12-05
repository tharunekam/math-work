import BandCounting

namespace Rule30TriangleUniform
open Rule30TriangleBand Rule30TriangleSum

def lag (R : Nat) := 2^(R+8)
def width (R : Nat) := 2*lag R+1
def settle (R : Nat) := (R+8)*lag R+R+2*lag R+1

def endpoint : Nat → Nat
  | 0 => 0
  | m+1 => endpoint m+width (endpoint m)

def loss : Nat → Nat
  | 0 => 0
  | m+1 => loss m+settle (endpoint m)+lag (endpoint m)

theorem packed_bound (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (m N : Nat) :
    m*N≤2*slab (clipped x) 0 (endpoint m) N+loss m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let R:=endpoint m
    obtain ⟨p,hp,hit⟩:=bounded_band x law left R
    change p≤lag R at hp
    have hp' : (R+8)*p≤(R+8)*lag R := Nat.mul_le_mul_left _ hp
    have each (t : Nat) (old : settle R≤t) :
        1≤win (clipped x t) R (width R)+win (clipped x (t+p)) R (width R) := by
      unfold settle at old
      obtain ⟨i,hi,bb⟩:=hit t (by omega)
      have inside : i<width R := by unfold width; omega
      rcases bb with first|second
      · have keep:=win_one (clipped x t) R i (width R) inside
        simp only [clipped,if_pos (by omega : R+i+1≤2*t)] at keep
        omega
      · have keep:=win_one (clipped x (t+p)) R i (width R) inside
        simp only [clipped,if_pos (by omega : R+i+1≤2*(t+p))] at keep
        omega
    have next:=one_band (fun t=>win (clipped x t) R (width R)) (settle R) p each N
    change N≤2*slab (clipped x) R (width R) N+settle R+p at next
    change m*N≤2*slab (clipped x) 0 R N+loss m at ih
    change (m+1)*N≤2*slab (clipped x) 0 (R+width R) N+(loss m+settle R+lag R)
    rw [Nat.succ_mul,slab_split,Nat.zero_add]
    omega

theorem defects_uniform (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (m N : Nat) :
    m*N≤2*defects x N+loss m := by
  have packed:=packed_bound x law left m N
  have sub:=slab_in_cone x (endpoint m) N
  omega

def threshold (K : Nat) := 2*loss (15*K+233)+105

/-- A threshold depending only on the desired excess, uniformly over every
initial configuration which is white at negative positions. -/
theorem triangle_uniform (K N : Nat) (large : threshold K≤N)
    (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) : 2*N^2+K*N≤5*mass x N := by
  let m:=15*K+233
  have d : (15*(K:Int)+233)*(N:Int)≤2*(defects x N:Int)+(loss m:Int) := by
    exact_mod_cast (defects_uniform x law left m N)
  have h : (2:Int)*(loss m:Int)+105≤(N:Int) := by exact_mod_cast large
  have c:=triangle_charge x law N
  have goal : (2:Int)*(N:Int)^2+(K:Int)*(N:Int)≤5*(mass x N:Int) := by nlinarith
  exact_mod_cast goal

end Rule30TriangleUniform
#print axioms Rule30TriangleUniform.packed_bound
#print axioms Rule30TriangleUniform.defects_uniform
#print axioms Rule30TriangleUniform.triangle_uniform
