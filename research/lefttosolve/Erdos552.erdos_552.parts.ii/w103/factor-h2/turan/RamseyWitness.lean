import TruncatedOrders

/-! A red/blue coloring which simultaneously avoids a red four-cycle and a blue
star with m leaves, on more than m vertices. The extra term is controlled by
the distance to the next usable prime. -/
namespace Ramsey552.RamseyWitness
open EdgePentagons RegularOrders

def BlueStar {N : Nat} (g : Graph (Fin N)) (m : Nat) : Prop :=
  ∃ x : Fin N, ∃ f : Fin m→Fin N,
    (∀ i j, f i=f j → i=j) ∧ ∀ i, x≠f i ∧ ¬g.adj x (f i)

theorem excludes_blue_star {m k : Nat} {g : Graph (Fin (m+k))} (regular : Degree g k) :
    ¬BlueStar g m := by
  rintro ⟨x,blue,bi,out⟩
  obtain ⟨red,ri,onto⟩ := regular x
  let A := (List.finRange k).map red
  let B := (List.finRange m).map blue
  have a : A.Nodup := List.Pairwise.map red (fun i j neq eq => neq (ri i j eq)) (List.nodup_finRange k)
  have b : B.Nodup := List.Pairwise.map blue (fun i j neq eq => neq (bi i j eq)) (List.nodup_finRange m)
  have ar {v} (h : v∈A) : g.adj x v := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact (onto v).mpr ⟨i,eq⟩
  have bs {v} (h : v∈B) : x≠v ∧ ¬g.adj x v := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact out i
  have distinct : (x::(A++B)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with l|r
      · exact g.loopless x (ar l)
      · exact (bs r).1 rfl
    · exact List.nodup_append.mpr ⟨a,b,fun v hv w hw eq => (bs hw).2 (eq ▸ ar hv)⟩
  have bound := distinct.length_le_of_subset (l₂:=List.finRange (m+k))
    (fun v _ => List.mem_finRange v)
  simp [A,B] at bound
  omega

theorem at_order {m k p : Nat} (two : 2≤k) (even : k%2=0)
    (prime : TruncatedOrders.Prime p) (start : (k+1)*p≤m+k) (stop : m+k≤p*p) :
    ∃ g : Graph (Fin (m+k)), Degree g k ∧ ¬BlueStar g m := by
  obtain ⟨g,reg⟩ := TruncatedOrders.realizes two even prime start stop
  exact ⟨g,reg,excludes_blue_star reg⟩

/-- A 101-vertex two-coloring with neither a red quadrilateral nor a blue 93-leaf star. -/
theorem order_101 : ∃ g : Graph (Fin 101), Degree g 8 ∧ ¬BlueStar g 93 :=
  at_order (m:=93) (k:=8) (p:=11) (by decide) (by decide) ⟨by decide,by decide⟩ (by decide) (by decide)

/-- A finite witness at every leaf count m with a prime at least two above
floor(sqrt m). The additive loss in square-root degree is at most its distance
from floor(sqrt m) plus two. -/
theorem from_prime {m p : Nat} (prime : TruncatedOrders.Prime p)
    (large : 6≤m.sqrt) (above : m.sqrt+2≤p) (near : p≤2*m.sqrt) :
    ∃ k g, 2≤k ∧ k%2=0 ∧ Degree g k ∧ ¬BlueStar (g : Graph (Fin (m+k))) m ∧
      m.sqrt≤k+(p-m.sqrt)+2 := by
  let s := m.sqrt
  let t := m/p
  let k := 2*((t-1)/2)
  have positive : 0<p := by omega
  have ss : s*s≤m := Nat.sqrt_le m
  have high : m<(s+1)*(s+1) := Nat.lt_succ_sqrt m
  have six : 6*s≤s*s := Nat.mul_le_mul_right s large
  have long : 3≤t := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    change p≤2*s at near
    omega
  have kt : k+1≤t := by dsimp [k]; omega
  have start : (k+1)*p≤m := Nat.le_trans (Nat.mul_le_mul_right p kt)
    (Nat.div_mul_le_self m p)
  have ps : s+2≤p := above
  have ks : k≤s := by
    by_cases fits : k≤s
    · exact fits
    · have cross := Nat.mul_le_mul (show s+1≤k+1 by omega) (show s+1≤p by omega)
      omega
  have ceiling := Nat.mul_self_le_mul_self ps
  have widen : (s+1)*(s+1)+s≤(s+2)*(s+2) := by grind
  have last : m+k≤p*p := by omega
  have two : 2≤k := by dsimp [k]; omega
  have even : k%2=0 := by dsimp [k]; omega
  obtain ⟨g,reg⟩ := TruncatedOrders.realizes two even prime
    (Nat.le_trans start (Nat.le_add_right m k)) last
  exact ⟨k,g,two,even,reg,excludes_blue_star reg,
    ObstructionPrimeGap.additive_deficit positive (by omega)⟩

/-- An arbitrarily small relative loss in the square-root term, simultaneously
at all sufficiently large star sizes. The sole analytic input is the ordinary
relative short-interval theorem for primes. -/
theorem every_large
    (primes : ∀ D : Nat, 0<D → ∃ A, ∀ s, A≤s →
      ∃ p, TruncatedOrders.Prime p ∧ s<p ∧ D*p≤(D+1)*s)
    (d : Nat) (pos : 0<d) :
    ∃ B, ∀ m≥B, ∃ k, ∃ g : Graph (Fin (m+k)),
      2≤k ∧ k%2=0 ∧ Degree g k ∧ ¬BlueStar g m ∧ d*m.sqrt≤(d+1)*(k+4) := by
  let D := d+1
  obtain ⟨A,interval⟩ := primes D (by dsimp [D]; omega)
  let T := A+8
  refine ⟨T*T,?_⟩
  intro m high
  let s := m.sqrt
  have sq : m<(s+1)*(s+1) := Nat.lt_succ_sqrt m
  have size : T≤s := by
    by_cases fit : T≤s
    · exact fit
    · have small := Nat.mul_self_le_mul_self (show s+1≤T by omega)
      omega
  obtain ⟨p,prime,above,close⟩ := interval (s+1) (by dsimp [T] at size; omega)
  have scale (x : Nat) : D*(2*x)=2*(D*x) := by grind
  have near : p≤2*s := by
    by_cases fit : p≤2*s
    · exact fit
    · have greater := Nat.mul_le_mul_left D (show 2*s+1≤p by omega)
      have big := Nat.mul_le_mul_right s (show 2≤D by dsimp [D];omega)
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, scale] at greater close
      dsimp [T] at size
      omega
  obtain ⟨k,g,two,even,regular,free,loss⟩ := from_prime (m:=m) prime
    (by change 6≤s;dsimp [T] at size;omega) (by change s+2≤p;omega) near
  refine ⟨k,g,two,even,regular,free,?_⟩
  change s≤k+(p-s)+2 at loss
  have add : s+(p-s)=p := by omega
  have weighted := Nat.mul_le_mul_left D loss
  have identity : D*s + D*(p-s)=D*p := by rw [←Nat.mul_add,add]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_two] at weighted close
  change d*s≤D*(k+4)
  have expand : D*s=d*s+s := by dsimp [D];grind
  have result : D*(k+4)=D*k+4*D := by grind
  omega

#print axioms at_order
#print axioms order_101
#print axioms every_large
#print axioms excludes_blue_star
#print axioms from_prime
end Ramsey552.RamseyWitness
