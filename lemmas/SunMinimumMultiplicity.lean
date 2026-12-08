import lemmas.SunMinimum250
import SunDensityCount

/-! Quantitative transfer from indices in the analytic sumset to distinct
first roots at the certified minimum second root. -/
namespace SunMinimumMultiplicity

open SunMinimum250 (D Q r input LowerBound)
open SunDensityCount (PositiveLowerDensity)

/-- Distinct indices in the sumset with the fixed norm progression. -/
def Source (T K m : Nat) : Prop := 0<m ∧ ∃ js : List Nat, js.Nodup ∧
  K≤js.length ∧ ∀ j ∈ js, ∃ k x y : Nat, m=D*k+(9^T)^j ∧ r+Q*k=x^2+y^2

/-- At least K distinct first roots give the minimal second root, 250. -/
def AtMinimum (K n : Nat) : Prop := LowerBound n ∧ ∃ roots : List Nat, roots.Nodup ∧
  K≤roots.length ∧ ∀ u ∈ roots, ∃ b x y : Nat, u=3^b ∧ n=u^2+250^2+x^2+y^2

theorem many {T K m : Nat} (hT : 0<T) (period : (9^T)%D=1) (pos : 0<K)
    (h : Source T K m) : AtMinimum K (input m) := by
  obtain ⟨_,js,nd,count,repr⟩ := h
  have each j (hj : j ∈ js) : LowerBound (input m) ∧
      ∃ x y : Nat, input m=(3^(2+T*j))^2+250^2+x^2+y^2 := by
    obtain ⟨k,x,y,hm,hs⟩ := repr j hj
    obtain ⟨_,u,v,_,he,lb⟩ := SunMinimum250.attains (j:=j) hT period hs
    rw [hm]
    exact ⟨lb,u,v,he⟩
  have ex : ∃ j, j ∈ js := by
    cases js with
    | nil => simp at count; omega
    | cons a tail => exact ⟨a,List.mem_cons_self ..⟩
  obtain ⟨j,hj⟩ := ex
  let f (j : Nat) := 3^(2+T*j)
  have inj {i j : Nat} (he : f i=f j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · have hi := SunMinimum250.first_root_strict hT lt
      change f i < f j at hi
      omega
    · exact same
    · have hi := SunMinimum250.first_root_strict hT gt
      change f j < f i at hi
      omega
  refine ⟨(each j hj).1,js.map f,List.pairwise_map.mpr (nd.imp (fun neq he => neq (inj he))), ?_, ?_⟩
  · simpa using count
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨x,y,rep⟩ := (each i hi).2
    exact ⟨2+T*i,x,y,rfl,rep⟩

/-- Positive lower density of the analytic source at any fixed positive
multiplicity gives positive lower density of the exact-minimum inputs. -/
theorem density {T K : Nat} (hT : 0<T) (period : (9^T)%D=1) (pos : 0<K)
    (analytic : PositiveLowerDensity (Source T K)) : PositiveLowerDensity (AtMinimum K) := by
  apply SunDensityCount.transfer_density (A:=81) (c:=SunChannel3125.C) (by decide) analytic
  intro X xs nd mem
  let f (m : Nat) := (SunChannel3125.C-81)+81*m
  have inj (a b : Nat) (eqn : f a=f b) : a=b := by
    dsimp [f] at eqn
    omega
  apply SunDensityCount.finite_transfer xs nd mem inj inj
  rintro m ⟨hm,hs⟩
  have mp := hs.1
  have big : 81 ≤ SunChannel3125.C := by decide +kernel
  have eqn : f m = input m := by unfold f input; omega
  have small : f m ≤ 81*X+SunChannel3125.C := by dsimp [f]; omega
  exact Or.inl ⟨small,eqn ▸ many hT period pos hs⟩

end SunMinimumMultiplicity
