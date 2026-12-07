module
prelude
public import AdditiveGrid2048

@[expose] public section
namespace Erdos41.DisplacedPhysicalWindow

/-- Use the checked offset grid on the translated row. The first violation
has enough cubic headroom for all the physical integers used below. -/
theorem headroom (a : Nat → Nat) (m : Nat) (large : 64*17769884893≤m)
    (inj : ∀i j,m<i → i≤3992*m → m<j → j≤3992*m → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,m<i ∧ i≤3992*m ∧ a i=x)) :
    ∃j,m<j ∧ j+m≤3993*m ∧ (j+m)^3<a j := by
  let t := 2*m/17769884893+1
  have positiveT : 0<t := by dsimp [t]; omega
  let g := AdditiveGrid2048.grid
  have inside (i : Nat) (lo : t*g.K g.J<i) (hi : i≤t*g.K 0) :
      m<m+i ∧ m+i≤3992*m := by
    change t*AdditiveGrid2048.grid.K AdditiveGrid2048.grid.J<i at lo
    change i≤t*AdditiveGrid2048.grid.K 0 at hi
    rw [AdditiveGrid2048.endpoints.1,Nat.mul_zero] at lo
    rw [AdditiveGrid2048.endpoints.2.1] at hi
    dsimp [t] at hi
    omega
  have restricted : ListTripleBridge.Unique
      (fun x => ∃i,t*g.K g.J<i ∧ i≤t*g.K 0 ∧ a (m+i)=x) := by
    intro xs ys hx hy lx ly eq
    have includeSite (x : Nat) (h : ∃i,t*g.K g.J<i ∧ i≤t*g.K 0 ∧ a (m+i)=x) :
        ∃j,m<j ∧ j≤3992*m ∧ a j=x := by
      obtain ⟨i,lo,hi,e⟩ := h
      exact ⟨m+i,(inside i lo hi).1,(inside i lo hi).2,e⟩
    exact unique xs ys (fun x h => includeSite x (hx x h))
      (fun x h => includeSite x (hy x h)) lx ly eq
  have v := g.offsetViolation 1 1 t (t^3) positiveT (Nat.pow_pos positiveT)
    (by decide) (by decide) rfl AdditiveGrid2048.separates (fun i => a (m+i))
    (fun i j il ih jl jh eq => by
      have same:=inj (m+i) (m+j) (inside i il ih).1 (inside i il ih).2
        (inside j jl jh).1 (inside j jl jh).2 eq
      omega) restricted
  have plain : ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*17769884893)^3<a (m+i) := by
    simpa only [g,AdditiveGrid2048.endpoints.1,AdditiveGrid2048.endpoints.2.1,
      AdditiveGrid2048.endpoints.2.2,Nat.mul_zero,Nat.one_mul] using v
  obtain ⟨i,positive,top,price⟩ := plain
  have cap : m+i+m≤i+t*17769884893 := by dsimp [t]; omega
  have room : m+i+m≤3993*m := by dsimp [t] at top; omega
  exact ⟨m+i,by omega,room,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left cap 3) price⟩

/-- The rank convention for a is zero based: if T is below its j-th
enumerated site, at most j sites can be counted by T. -/
theorem counting (a count : Nat → Nat) (m : Nat) (large : 64*17769884893≤m)
    (inj : ∀i j,m<i → i≤3992*m → m<j → j≤3992*m → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,m<i ∧ i≤3992*m ∧ a i=x))
    (countThrough : ∀j T,m<j → j≤3992*m → T<a j → count T≤j) :
    ∃j,m<j ∧ j+m≤3993*m ∧
      ∀T,(j+m/2)^3≤T → T≤(j+m)^3 → (8001*count T)^3<8000^3*T := by
  obtain ⟨j,after,fit,spike⟩ := headroom a m large inj unique
  refine ⟨j,after,fit,?_⟩
  intro T low high
  have counts := countThrough j T after (by omega) (Nat.lt_of_le_of_lt high spike)
  have ratio : 8001*count T<8000*(j+m/2) := by omega
  have cube := Nat.pow_lt_pow_left ratio (by decide : (3:Nat)≠0)
  rw [Nat.mul_pow 8000 (j+m/2)] at cube
  exact Nat.lt_of_lt_of_le cube (Nat.mul_le_mul_left _ low)

end Erdos41.DisplacedPhysicalWindow
#print axioms Erdos41.DisplacedPhysicalWindow.headroom
#print axioms Erdos41.DisplacedPhysicalWindow.counting
