module
prelude
public import Init
public import CrossingBoxes
public import Init.Grind

@[expose] public section
namespace Erdos41.CrossingHorizon
open CrossingBoxes

def Increasing (f : Nat → Nat) : Prop := ∀i j,i<j → f i<f j
def Gaps (f : Nat → Nat) (G : Nat) : Prop := ∀i,f (i+1)≤f i+G*(i+1)^2

theorem mono {f : Nat → Nat} (inc : Increasing f) {i j : Nat} (le : i≤j) : f i≤f j := by
  by_cases eq : i=j
  · subst j; exact Nat.le_refl _
  · exact Nat.le_of_lt (inc i j (by omega))

theorem injective {f : Nat → Nat} (inc : Increasing f) {i j : Nat} : f i=f j ↔ i=j := by
  constructor
  · intro eq
    by_cases left : i<j
    · have := inc i j left; omega
    by_cases right : j<i
    · have := inc j i right; omega
    omega
  · rintro rfl; rfl

private theorem support (f : Nat → Nat) (i j k : Nat) :
    ∀a∈[f i,f j,f k],∃n,f n=a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨i,rfl⟩
  · exact ⟨j,rfl⟩
  · exact ⟨k,rfl⟩

def total (f : Nat → Nat) (m : Nat) (t : Triple) := f t.1+f (m+t.2.1)+f (2*m+t.2.2)

/-- Three disjoint rank intervals yield m³ distinct nonnegative triple sums. -/
theorem lower (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (m : Nat) : m*m*m≤3*f (3*m)+1 := by
  have distinct : ((box m m).map (total f m)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (distinct_box m m)
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h h' ne eq
    obtain ⟨am,bm,cm⟩ := mem_box.mp h
    obtain ⟨am',bm',cm'⟩ := mem_box.mp h'
    have perm := valid _ _ (support f a (m+b) (2*m+c)) (support f a' (m+b') (2*m+c')) rfl rfl
      (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,total] using eq)
    have au := perm.mem_iff.mp (show f a∈[f a,f (m+b),f (2*m+c)] by simp)
    have bu := perm.mem_iff.mp (show f (m+b)∈[f a,f (m+b),f (2*m+c)] by simp)
    have cu := perm.mem_iff.mp (show f (2*m+c)∈[f a,f (m+b),f (2*m+c)] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,injective inc] at au bu cu
    obtain rfl : a=a' := by omega
    obtain rfl : b=b' := by omega
    obtain rfl : c=c' := by omega
    exact ne rfl
  have subset : (box m m).map (total f m) ⊆ List.range (3*f (3*m)+1) := by
    intro y hy
    obtain ⟨⟨a,b,c⟩,h,rfl⟩ := List.mem_map.mp hy
    obtain ⟨am,bm,cm⟩ := mem_box.mp h
    have lo := mono inc (i:=a) (j:=3*m) (by omega)
    have mi := mono inc (i:=m+b) (j:=3*m) (by omega)
    have hi := mono inc (i:=2*m+c) (j:=3*m) (by omega)
    apply List.mem_range.mpr
    change f a+f (m+b)+f (2*m+c)<3*f (3*m)+1
    omega
  simpa only [List.length_map,List.length_range,length_box] using distinct.length_le_of_subset subset

/-- A common gap bound on a rank interval controls its total span. -/
theorem span {f : Nat → Nat} {G : Nat} (gap : Gaps f G) (a n T : Nat) (top : a+n≤T) :
    f (a+n)≤f a+n*(G*T^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (by omega)
    have one := gap (a+n)
    have cost := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show a+n+1≤T by omega) 2)
    rw [Nat.succ_mul,←Nat.add_assoc a n 1]
    omega

theorem horizon (f : Nat → Nat) (G : Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (gap : Gaps f G) :
    ∃D,0<D ∧ ∀m,0<m → 2*f (3*m)≤f (D*m) := by
  let A := f 0+27*G
  let K := 6*A+4
  refine ⟨3*K,by dsimp [K]; omega,fun m pos => ?_⟩
  let V := m*m*m
  have vm : 0<V := Nat.mul_pos (Nat.mul_pos pos pos) pos
  have raw := span gap 0 (3*m) (3*m) (by omega)
  simp only [Nat.zero_add] at raw
  have e : (3*m)*(G*(3*m)^2)=27*G*V := by dsimp [V]; grind only
  rw [e] at raw
  have base : f 0≤f 0*V := Nat.le_mul_of_pos_right _ vm
  have bound : f (3*m)≤A*V := by dsimp only [A]; rw [Nat.add_mul]; omega
  have lb := lower f inc valid (K*m)
  have join : 3*(K*m)=(3*K)*m := by ac_rfl
  rw [join] at lb
  have large : K*V≤K*m*(K*m)*(K*m) := calc
    _=(K*m)*m*m := by dsimp only [V]; ac_rfl
    _≤(K*m)*(K*m)*(K*m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (K*m) (Nat.le_mul_of_pos_left m (by dsimp [K]; omega)))
        (Nat.le_mul_of_pos_left m (by dsimp [K]; omega))
  have id : K*V=6*(A*V)+4*V := by dsimp only [K]; rw [Nat.add_mul,Nat.mul_assoc]
  omega

end Erdos41.CrossingHorizon
#print axioms Erdos41.CrossingHorizon.lower
#print axioms Erdos41.CrossingHorizon.span
#print axioms Erdos41.CrossingHorizon.horizon
