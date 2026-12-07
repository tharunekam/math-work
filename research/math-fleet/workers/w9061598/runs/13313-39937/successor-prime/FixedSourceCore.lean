prelude
import Init.Omega
import Init.RCases
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Sum

namespace Erdos1052.FixedSourceCore

theorem residueBound (N t z M : Nat) (ht : 0 < t) (hM : 2 < M)
    (hn : 0 < N % M) (hz : z*(t-1) ≤ 2*N)
    (cut : 2*N < (M-N%M)*(M-2))
    (multiple : M ∣ t+1 → M ∣ N+z) : ¬ M ∣ t+1 := by
  intro h
  have hlo : M-N%M ≤ z := by
    by_contra neg
    have hnlt : N%M < M := Nat.mod_lt _ (by omega)
    have hlt : N%M+z < M := by omega
    have hzmod : (N+z)%M=0 := Nat.mod_eq_zero_of_dvd (multiple h)
    have he : (N%M+z)%M=(N+z)%M := Nat.mod_add_mod _ _ _
    rw [Nat.mod_eq_of_lt hlt, hzmod] at he
    omega
  have hMt : M ≤ t+1 := Nat.le_of_dvd (by omega) h
  have hp := Nat.mul_le_mul hlo (show M-2 ≤ t-1 by omega)
  omega

inductive SuccessorPath (N : Nat) : Nat → Prop
  | root (q p : Nat) (positive : 0 < p) (eqn : N=p*q) : SuccessorPath N q
  | next {q : Nat} (before : SuccessorPath N q) (t d : Nat)
      (hd : 2 ≤ d) (eqn : q+1=d*t) : SuccessorPath N t

theorem SuccessorPath.interval {N t : Nat} (path : SuccessorPath N t) :
    ∃ h k : Nat, k<h ∧ N+k=h*t := by
  induction path with
  | root q p hp eqn => exact ⟨p, 0, hp, by simpa using eqn⟩
  | next before t d hd eqn ih =>
    obtain ⟨h,k,hkh,hlin⟩ := ih
    refine ⟨h*d,k+h,?_,?_⟩
    · have hh := Nat.mul_le_mul_left h hd
      omega
    · have hh := congrArg (fun x : Nat => h*x) eqn
      simp only [Nat.mul_add, Nat.mul_one] at hh
      calc
        N+(k+h) = (N+k)+h := by omega
        _ = (h*d)*t := by rw [hlin]; simpa only [Nat.mul_assoc] using hh

theorem allDepthCut (N t M : Nat) (path : SuccessorPath N t)
    (ht : 0<t) (hM : 2<M) (hn : 0<N%M)
    (cut : 2*N < (M-N%M)*(M-2)) : ¬ M ∣ t+1 := by
  obtain ⟨h,k,hkh,hcount⟩ := path.interval
  have hid : N+(h+k)=h*(t+1) := by
    rw [Nat.mul_add, Nat.mul_one, ← hcount]
    omega
  refine residueBound N t (h+k) M ht hM hn ?_ cut ?_
  · obtain ⟨l,hl⟩ : ∃ l, h=k+l := ⟨h-k,by omega⟩
    obtain ⟨v,hv⟩ : ∃ v, t=v+1 := ⟨t-1,by omega⟩
    rw [hl,hv] at hcount ⊢
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.mul_one] at hcount ⊢
    omega
  · rintro ⟨w,hw⟩
    refine ⟨h*w,?_⟩
    rw [hid,hw]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def layerA : Nat := (13313^64+1)/2
def layerB : Nat := (39937^64+1)/2
def residualC : Nat := (2^3328+1)/((2^256+1)*13313*39937)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem allDepthA {t : Nat} (path : SuccessorPath layerA t) (ht : 0<t) :
    ¬ 2^439 ∣ t+1 :=
  allDepthCut layerA t (2^439) path ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem allDepthB {t : Nat} (path : SuccessorPath layerB t) (ht : 0<t) :
    ¬ 2^491 ∣ t+1 :=
  allDepthCut layerB t (2^491) path ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem allDepthC {t : Nat} (path : SuccessorPath residualC t) (ht : 0<t) :
    ¬ 2^1524 ∣ t+1 :=
  allDepthCut residualC t (2^1524) path ht (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem segmentBudget (xs : List Nat) (S L : Nat) (total : xs.sum=S)
    (each : ∀ x ∈ xs, S+x≤L) : (xs.length+1)*S ≤ xs.length*L := by
  have bound : ∀ ys : List Nat, (∀ x ∈ ys, S+x≤L) →
      ys.length*S+ys.sum ≤ ys.length*L := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro h
      have first := h y (by simp)
      have rest := ih (fun x hx => h x (by simp [hx]))
      simp only [List.length_cons, List.sum_cons, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
      omega
  have h := bound xs each
  rw [total] at h
  simpa only [Nat.add_mul, Nat.one_mul] using h

#print axioms residueBound
#print axioms SuccessorPath.interval
#print axioms allDepthCut
#print axioms allDepthA
#print axioms allDepthB
#print axioms allDepthC
#print axioms segmentBudget
end Erdos1052.FixedSourceCore
