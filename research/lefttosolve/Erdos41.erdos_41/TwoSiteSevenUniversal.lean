module
public import RoundedGraft
public import Init.ByCases
public import Init.GrindInstances.Ring.Nat
@[expose] public section
namespace Erdos41.TwoSiteSevenUniversal
open PrefixTransplant RoundedGraft

def Old (t x : Nat) : Prop := x=0 ∨ x=t

private theorem form (t : Nat) (w : List Nat) (hw : Supported (Old t) w) :
    ∃ a b : Nat, w.length=a+b ∧ w.sum=b*t ∧
      w.Perm (List.replicate a 0++List.replicate b t) := by
  induction w with
  | nil => exact ⟨0,0,rfl,by simp,.nil⟩
  | cons x w ih =>
    obtain ⟨a,b,lens,sums,shape⟩ := ih (fun z hz=>hw z (List.mem_cons_of_mem _ hz))
    rcases hw x (by simp) with e|e
    · subst x
      refine ⟨a+1,b,?_,?_,?_⟩
      · simp only [List.length_cons,lens]
        omega
      · simp [sums]
      · simpa only [List.replicate_succ,List.cons_append] using shape.cons 0
    · subst x
      refine ⟨a,b+1,?_,?_,?_⟩
      · simp only [List.length_cons,lens]
        omega
      · simp only [List.sum_cons,sums,Nat.succ_mul]
        omega
      · simpa only [List.replicate_succ] using List.perm_cons_append_cons t shape

theorem two_site {h t : Nat} (ht : 0<t) : UniqueAt h (Old t) := by
  intro l r hl hr nl nr he
  obtain ⟨a,b,ls,lv,lp⟩ := form t l hl
  obtain ⟨i,j,rs,rv,rp⟩ := form t r hr
  have e : t*b=t*j := by
    rw [Nat.mul_comm t b,Nat.mul_comm t j]
    omega
  have eb := Nat.mul_left_cancel ht e
  have ea : a=i := by omega
  subst i
  subst j
  exact lp.trans rp.symm

private theorem residues (a b k l : Nat)
    (hk : 0<k) (hl : 0<l) (hu : a+k≤3) (hv : b+l≤3)
    (he : (a+3*k)%7=(b+3*l)%7) : a=b ∧ k=l := by
  have ka : k=1 ∨ k=2 ∨ k=3 := by omega
  have la : l=1 ∨ l=2 ∨ l=3 := by omega
  have aa : a=0 ∨ a=1 ∨ a=2 := by omega
  have ba : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases ka with h|h|h <;> rcases la with g|g|g <;>
    rcases aa with p|p|p <;> rcases ba with q|q|q <;>
    subst k <;> subst l <;> subst a <;> subst b <;> omega

private theorem seven_separates (u v : Nat) (bound : 3*(7*u+1)<7*v+3) :
    Separates 3 (7*v+3) 7 1 0 (Old (7*u+1)) := by
  intro k l s t x y hs ht h₁ h₂
  obtain ⟨w,hw,lw,sw,nox⟩ := hs
  obtain ⟨r,hr,lr,sr,noy⟩ := ht
  obtain ⟨a,b,wl,ws,_⟩ := form _ w hw
  obtain ⟨i,j,rl,rs,_⟩ := form _ r hr
  have be : b+k≤3 := by omega
  have je : j+l≤3 := by omega
  have eqn : s+7*x=t+7*y := by simpa using Nat.le_antisymm h₁ h₂
  have se : s=b*(7*u+1)+(7*v+3)*k := by rw [sw,ws]
  have te : t=j*(7*u+1)+(7*v+3)*l := by rw [sr,rs]
  have old_bound (n : Nat) (hn : n≤3) : n*(7*u+1)<7*v+3 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) bound
  by_cases kz : k=0
  · subst k
    have ex := nox rfl
    have es : s=b*(7*u+1) := by simpa using se
    have sb := old_bound b (by omega)
    by_cases lz : l=0
    · exact ⟨by have ey:=noy lz; omega,by omega⟩
    · have ge := Nat.mul_le_mul_left (7*v+3) (show 1≤l by omega)
      simp only [Nat.mul_one] at ge
      omega
  · by_cases lz : l=0
    · subst l
      have ey := noy rfl
      have et : t=j*(7*u+1) := by simpa using te
      have tb := old_bound j (by omega)
      have ge := Nat.mul_le_mul_left (7*v+3) (show 1≤k by omega)
      simp only [Nat.mul_one] at ge
      omega
    · have flatten (n c x : Nat) :
          n*(7*u+1)+(7*v+3)*c+7*x=(n+3*c)+7*(n*u+v*c+x) := by grind
      have e' := eqn
      rw [se,te,flatten,flatten] at e'
      have em := congrArg (fun z : Nat=>z%7) e'
      simp only [Nat.add_mul_mod_self_left] at em
      obtain ⟨ej,ek⟩ := residues b j k l (by omega) (by omega) be je em
      have est : s=t := by rw [se,te,ej,ek]
      exact ⟨by omega,ek⟩

/-- Every B₃ donor can be placed after this normalized two-site seed at
integer slope seven, simultaneously for every donor admitting one site. -/
theorem all_donors (u v : Nat) (bound : 3*(7*u+1)<7*v+3)
    (P : Nat → Prop) (hp : B3 P) (seed : Nat) (hs : P seed) :
    B3 (Join (Old (7*u+1)) P (fun x=> (7*v+3)+7*x)) := by
  exact graft (h:=3) (p:=7) (q:=1) (R:=0) (two_site (by omega)) hp
    0 seed (Or.inl rfl) hs (fun x=>7*x) (by intro x; simp)
    (seven_separates u v bound)

end Erdos41.TwoSiteSevenUniversal
#print axioms Erdos41.TwoSiteSevenUniversal.two_site
#print axioms Erdos41.TwoSiteSevenUniversal.all_donors
