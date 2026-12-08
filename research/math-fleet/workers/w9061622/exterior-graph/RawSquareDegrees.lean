module

public import RawHostCommutator
public import SquareQuotient

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

variable {n : Nat} {G : Graph n}

/-- A marked square of the actual leave in a host of unrestricted vertex degrees. -/
structure Square (G : Graph n) where
  core : Fin 4 → Fin n
  injective : HostCubic.Injective core
  whole : HostCubic.wholeLeave (fun u v => G.edge u v=true) core

private theorem missing_iff (S : Square G) (a : Fin 4) (v : Fin n) :
    Missing G (S.core a) v ↔ v=S.core (firstAcross a) ∨ v=S.core (secondAcross a) := by
  constructor
  · rintro ⟨ne,none⟩
    obtain ⟨b,rfl,h⟩ := (S.whole _ _ ne).1 none
    rcases (across_iff _ _).mp h with rfl|rfl <;> simp
  · intro hit
    have idx : ∃ b, v=S.core b ∧ a.val%2≠b.val%2 := by
      rcases hit with h|h
      · exact ⟨_,h,(across_iff _ _).mpr (.inl rfl)⟩
      · exact ⟨_,h,(across_iff _ _).mpr (.inr rfl)⟩
    obtain ⟨b,rfl,opp⟩ := idx
    have ne : S.core a≠S.core b := fun h => opp (congrArg (fun j : Fin 4 => j.val%2) (S.injective h))
    exact ⟨ne,(S.whole _ _ ne).2 ⟨_,rfl,opp⟩⟩

private theorem leave_row (S : Square G) (a : Fin 4) (v : Fin n) :
    leave G (S.core a) v=(if v=S.core (firstAcross a) then 1 else 0)+(if v=S.core (secondAcross a) then 1 else 0) := by
  classical
  have d : ∀ a : Fin 4, firstAcross a≠secondAcross a := by decide
  have ne : S.core (firstAcross a)≠S.core (secondAcross a) := fun h => d a (S.injective h)
  unfold leave
  rw [missing_iff]
  by_cases e : v=S.core (firstAcross a)
  · simp [e,ne]
  · by_cases h : v=S.core (secondAcross a) <;> simp [e,h,Ne.symm ne]

private theorem sum_against (f : Fin n → Nat) (x : Fin n) :
    finiteSum (fun z => f z*(if z=x then 1 else 0))=f x := by
  rw [sum_congr (g:=fun z => if z=x then f x else 0) (fun z => ?_),select_sum]
  by_cases e : z=x <;> simp [e]

private theorem restrict_sum (S : Square G) (a : Fin 4) (f : Fin n → Nat) :
    finiteSum (fun z => f z*leave G (S.core a) z) = f (S.core (firstAcross a))+f (S.core (secondAcross a)) := by
  simp only [leave_row,Nat.mul_add,sum_add,sum_against]

/-- The degree commutator localized to any two leave squares, including the
same square. No assumption relates degrees of their vertices. -/
theorem local_commutator (S T : Square G) (a b : Fin 4) :
    adjacency G (S.core a) (T.core (firstAcross b)) + adjacency G (S.core a) (T.core (secondAcross b)) +
      degree G (T.core b) + degree G (S.core a)*adjacency G (S.core a) (T.core b) =
    adjacency G (S.core (firstAcross a)) (T.core b) + adjacency G (S.core (secondAcross a)) (T.core b) +
      degree G (S.core a) + adjacency G (S.core a) (T.core b)*degree G (T.core b) := by
  have h := host_leave_commutator G (S.core a) (T.core b)
  unfold product at h
  rw [sum_congr (fun z => congrArg (fun k => adjacency G (S.core a) z*k) (leave_sym G z (T.core b))),
      sum_congr (fun z => Nat.mul_comm (leave G (S.core a) z) (adjacency G z (T.core b))),
      restrict_sum,restrict_sum] at h
  exact h

private theorem symmetric_even (K : NatMatrix n n) (symm : ∀ u v, K u v=K v u) (zero : ∀ u, K u u=0) :
    ∃ d, finiteSum (fun x => finiteSum (K x))=d+d := by
  let upper (u v : Fin n) := if u.val<v.val then K u v else 0
  have split (x y : Fin n) : K x y=upper x y+upper y x := by
    by_cases e : x=y
    · subst y; simp [upper,zero]
    · by_cases h : x.val<y.val
      · simp [upper,h,Nat.not_lt.mpr (Nat.le_of_lt h)]
      · have k : y.val<x.val := by have ne := fun ve => e (Fin.ext ve); omega
        simp [upper,h,k,symm x y]
  refine ⟨finiteSum (fun x => finiteSum (upper x)),?_⟩
  rw [sum_congr (fun x => (sum_congr (split x)).trans (sum_add (upper x) (fun y => upper y x))),sum_add,←sum_swap upper]

/-- The number of neighbors not paired in a triangle through the vertex is
the number of original edges to its two leave neighbors, modulo two. -/
theorem odd_internal_count (S : Square G) (a : Fin 4) (odd : degree G (S.core a)%2=1) :
    adjacency G (S.core a) (S.core (firstAcross a)) + adjacency G (S.core a) (S.core (secondAcross a))=1 := by
  let u := S.core a
  let A := adjacency G
  let K (x y : Fin n) := A u x*(A x y*A y u)
  have symm (x y) : K x y=K y x := by
    change adjacency G u x*(adjacency G x y*adjacency G y u)=adjacency G u y*(adjacency G y x*adjacency G x u)
    rw [adj_sym G x y,adj_sym G y u,adj_sym G x u]
    ac_rfl
  have zero (x) : K x x=0 := by simp [K,A,adjacency,G.loopless]
  obtain ⟨d,twice⟩ := symmetric_even K symm zero
  have active (x : Fin n) : finiteSum (K x) + A u x * leave G u x=A u x := by
    rw [show finiteSum (K x)=A u x*product A A x u from sum_scale _ _,←Nat.mul_add,leave_sym G u x]
    by_cases e : G.edge u x=true
    · have ne : x≠u := by rintro rfl; rw [G.loopless] at e; contradiction
      have h := congrFun (congrFun (host_square G) x) u
      change product A A x u+leave G x u+(if x=u then 1 else 0)=1+(if x=u then degree G x else 0) at h
      simp only [if_neg ne,Nat.add_zero] at h
      rw [h,Nat.mul_one]
    · have z : A u x=0 := by simp [A,adjacency,Bool.eq_false_iff.mpr e]
      simp [z]
  have total := sum_congr active
  rw [sum_add,twice] at total
  change d+d+finiteSum (fun x => adjacency G u x * leave G (S.core a) x)=degree G u at total
  rw [restrict_sum] at total
  have bit (v : Fin n) : adjacency G u v≤1 := by unfold adjacency; cases G.edge u v <;> decide
  have b := bit (S.core (firstAcross a))
  have c := bit (S.core (secondAcross a))
  change degree G u%2=1 at odd
  change adjacency G u (S.core (firstAcross a)) + adjacency G u (S.core (secondAcross a))=1
  omega

#print axioms local_commutator
#print axioms odd_internal_count

end Erdos552.RawSquareHost
