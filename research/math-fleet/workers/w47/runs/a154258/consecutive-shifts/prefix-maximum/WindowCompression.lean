module
prelude
public import PrefixFibonacci
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.WindowCompression
open SunA154258.HardRectangle SunA154258.ConsecutiveShifts.PrefixFibonacci

def val (s t : Nat) := fastFib s + (fastFib t)^2
def good (s t : Nat) := 2 ≤ s ∧ 2 ≤ t ∧ (fastFib s % 2 = 1 ∨ fastFib t % 2 = 1)
def rect (K s t : Nat) := good s t ∧ s ≤ 2*K ∧ t ≤ K

/-- Two nonnegative offsets express one common signed, parity-preserving translation. -/
def Moved {ι : Type} (K : Nat) (s t : ι → Nat) : Prop :=
  ∃ old new : Nat, old%2=new%2 ∧ ∀ i, ∃ a b, rect K a b ∧ val (s i) (t i)+new=val a b+old

private theorem small_linear (x : Nat) : ∃ a, 2 ≤ a ∧ a ≤ 3 ∧ fastFib a%2=fastFib x%2 := by
  by_cases p : fastFib x%2=1
  · exact ⟨2,by decide,by decide,by rw [p]; decide⟩
  · have q : fastFib x%2=0 := by omega
    exact ⟨3,by decide,by decide,by rw [q]; decide⟩

private theorem small_square (T : Nat) : ∃ b, 2 ≤ b ∧ b ≤ 6 ∧ fastFib b%2=fastFib T%2 ∧
    (fastFib b)^2%2=(fastFib T)^2%2 ∧ ∃ a c, good a c ∧ a ≤ 10 ∧ c ≤ 4 ∧ val a c=(fastFib b)^2 := by
  have sq (n : Nat) : n^2%2=n%2 := by
    rw [Nat.pow_succ,Nat.pow_one,Nat.mul_mod]
    have h := Nat.mod_lt n (by decide : 0 < 2)
    by_cases z : n%2=0
    · rw [z]; decide
    · have e : n%2=1 := by omega
      rw [e]; decide
  by_cases p : fastFib T%2=1
  · refine ⟨4,by decide,by decide,by rw [p]; decide,?_,6,2,by unfold good; decide,by decide,by decide,by decide⟩
    rw [sq,sq,p]; decide
  · have q : fastFib T%2=0 := by omega
    refine ⟨6,by decide,by decide,by rw [q]; decide,?_,10,4,by unfold good; decide,by decide,by decide,by decide⟩
    rw [sq,sq,q]; decide

/-- This is the numerical Fibonacci index-gap lemma, isolated from the set argument. -/
def LinearCap (K H : Nat) := ∀ x y, 2≤y → x<y →
  fastFib y ≤ fastFib x + (fastFib K)^2 + H → y ≤ 2*K

/-- If every square index is bounded, a whole cluster translates at once. -/
theorem bounded_squares {ι : Type} (K H : Nat) (hK : 6≤K) (cap : LinearCap K H)
    (s t : ι → Nat) (r : ι) (e : ∀ i,good (s i) (t i)) (bound : ∀ i,t i≤K)
    (close : ∀ i j,val (s i) (t i)<val (s j) (t j)+H) : Moved K s t := by
  by_cases same : ∀ i, s i=s r
  · obtain ⟨a,ha,ha',par⟩ := small_linear (s r)
    refine ⟨fastFib (s r),fastFib a,par.symm,?_⟩
    intro i
    have eg := e i
    have po : fastFib a%2=1 ∨ fastFib (t i)%2=1 := by
      rcases eg.2.2 with h|h
      · exact Or.inl (par.trans ((congrArg (fun n => fastFib n%2) (same i)).symm.trans h))
      · exact Or.inr h
    refine ⟨a,t i,⟨⟨ha,eg.2.1,po⟩,by omega,bound i⟩,?_⟩
    unfold val
    rw [same i]
    omega
  · have diff : ∃ z,s z ≠ s r := Classical.byContradiction (fun h => same (fun z =>
      Classical.byContradiction (fun q => h ⟨z,q⟩)))
    have pc (i j : ι) (lt : s j<s i) : s i ≤ 2*K := by
      have b := Nat.pow_le_pow_left (fib_mono _ _ (bound j)) 2
      have h := close i j
      unfold val at h
      exact cap _ _ (e i).1 lt (by omega)
    refine ⟨0,0,rfl,?_⟩
    intro i
    obtain ⟨z,hz⟩ := diff
    have other : ∃ j, s i ≠ s j := by
      by_cases h : s i=s r
      · exact ⟨z,fun h' => hz (h'.symm.trans h)⟩
      · exact ⟨r,h⟩
    obtain ⟨j,h⟩ := other
    have bi : s i ≤ 2*K := by
      by_cases l : s j<s i
      · exact pc i j l
      · have p := pc j i (by omega)
        omega
    exact ⟨s i,t i,⟨e i,bi,bound i⟩,rfl⟩

/-- A common square level is movable even if its index and the ordinary indices are arbitrarily large. -/
theorem common_square {ι : Type} (K H : Nat) (hK : 6≤K) (cap : LinearCap K H)
    (s : ι → Nat) (r : ι) (T : Nat) (e : ∀ i,good (s i) T)
    (close : ∀ i j,val (s i) T<val (s j) T+H) : Moved K s (fun _ => T) := by
  obtain ⟨b,hb,lim,par,sqpar,_⟩ := small_square T
  have em (i : ι) : good (s i) b :=
    ⟨(e i).1,hb,((e i).2.2).elim Or.inl (fun h => Or.inr (par.trans h))⟩
  have cm (i j : ι) : val (s i) b < val (s j) b+H := by
    have q := close i j
    unfold val at q ⊢
    omega
  obtain ⟨old,new,hpar,hits⟩ := bounded_squares K H hK cap s (fun _ => b) r em (fun _ => by omega) cm
  refine ⟨old+(fastFib T)^2,new+(fastFib b)^2,?_,?_⟩
  · calc
      _ = (old%2 + (fastFib T)^2%2)%2 := Nat.add_mod _ _ _
      _ = (new%2 + (fastFib b)^2%2)%2 := by rw [hpar,sqpar]
      _ = _ := (Nat.add_mod _ _ _).symm
  · intro i
    obtain ⟨a,c,ok,h⟩ := hits i
    refine ⟨a,c,ok,?_⟩
    change val (s i) b + new = val a c + old at h
    change val (s i) T + (new+(fastFib b)^2) = val a c + (old+(fastFib T)^2)
    unfold val at h ⊢
    omega

/-- The oriented near-collision fact needed for arbitrary finite clusters. -/
def StrictLevels (K H : Nat) := ∀ s t v u, good s t → good v u → K<t → u<t →
  val s t ≠ val v u → val s t < val v u + H → val v u < val s t + H →
  val v u = (fastFib t)^2

/-- One common even translation works for every distinct point simultaneously. The chosen
index r attains the largest square index among the representations. -/
theorem move_cluster {ι : Type} (K H : Nat) (hK : 6≤K) (hH : H<fastFib (K-3))
    (cap : LinearCap K H) (near : StrictLevels K H) (s t : ι → Nat) (r : ι)
    (maxT : ∀ i, t i≤t r) (e : ∀ i,good (s i) (t i))
    (inj : ∀ i j,val (s i) (t i)=val (s j) (t j) → i=j)
    (close : ∀ i j,val (s i) (t i)<val (s j) (t j)+H) : Moved K s t := by
  by_cases low : t r≤K
  · exact bounded_squares K H hK cap s t r e (fun i => Nat.le_trans (maxT i) low) close
  by_cases all_top : ∀ i,t i=t r
  · have eg (i : ι) : good (s i) (t r) := by simpa only [all_top i] using e i
    have cg (i j : ι) : val (s i) (t r)<val (s j) (t r)+H := by
      simpa only [all_top i,all_top j] using close i j
    obtain ⟨old,new,par,hits⟩ := common_square K H hK cap s r (t r) eg cg
    exact ⟨old,new,par,fun i => by simpa only [all_top i] using hits i⟩
  have ex : ∃ j,t j<t r := Classical.byContradiction (fun h => all_top (fun i => by
    have le := maxT i
    have nl : ¬t i<t r := fun lt => h ⟨i,lt⟩
    omega))
  obtain ⟨j,hj⟩ := ex
  have bare (i : ι) (lt : t i<t r) : val (s i) (t i)=(fastFib (t r))^2 :=
    near _ _ _ _ (e r) (e i) (by omega) lt (fun eq => by
      have same := congrArg t (inj r i eq)
      omega) (close r i) (close i r)
  obtain ⟨b,hb,lim,pb,sqb,a,c,eac,ha,hc,vac⟩ := small_square (t r)
  refine ⟨(fastFib (t r))^2,(fastFib b)^2,sqb.symm,?_⟩
  intro i
  by_cases top : t i=t r
  · have positive := close i j
    rw [bare j hj,top] at positive
    unfold val at positive
    have sb : s i≤2*K := Classical.byContradiction (fun no => by
      have m := fib_mono (K-3) (s i) (by omega)
      omega)
    have sm : good (s i) b := by
      have po := (e i).2.2
      rw [top] at po
      exact ⟨(e i).1,hb,po.elim Or.inl (fun h => Or.inr (pb.trans h))⟩
    refine ⟨s i,b,⟨sm,sb,by omega⟩,?_⟩
    unfold val
    rw [top]
    omega
  · have lt : t i<t r := by have := maxT i; omega
    exact ⟨a,c,⟨eac,by omega,by omega⟩,by rw [bare i lt,vac,Nat.add_comm]⟩

#print axioms move_cluster

#print axioms bounded_squares
#print axioms common_square
end SunA154258.ConsecutiveShifts.WindowCompression
