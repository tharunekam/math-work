import FleetHelpers.CopositiveFaces

noncomputable section
namespace FleetHelpers.CopositiveSupport
open Finset CopositiveFaces
variable {I : Type*} [Fintype I] [DecidableEq I]

def live (x : I→ℝ) : Finset I := univ.filter fun i=>x i≠0
def bad (M : Matrix I) (x : I→ℝ) := (∀ i,0≤x i) ∧ pair M x x<0
def minimal (M : Matrix I) (x : I→ℝ) :=
  bad M x ∧ ∀ z,bad M z→(live x).card≤(live z).card

theorem obtain_minimal (M : Matrix I) (h : ∃ x,bad M x) : ∃ x,minimal M x := by
  classical
  have existsSize : ∃ k,∃ x,bad M x ∧ (live x).card=k := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,ok,eq⟩ := Nat.find_spec existsSize
  refine ⟨x,ok,?_⟩
  intro z hz
  rw [eq]
  exact Nat.find_min' existsSize ⟨z,hz,rfl⟩

def delta (i j : I) (u v : ℝ) (k : I) :=
  (if k=i then u else 0)-(if k=j then v else 0)

theorem row_delta (M : Matrix I) (i j k : I) (u v : ℝ) :
    row M (delta i j u v) k=M k i*u-M k j*v := by
  simp [row,delta,mul_sub,mul_ite,sum_sub_distrib]

theorem delta_value (M : Matrix I) (sym : ∀ i j,M i j=M j i) (i j : I) (u v : ℝ) :
    pair M (delta i j u v) (delta i j u v)=
    M i i*u^2-2*M i j*u*v+M j j*v^2 := by
  unfold pair
  simp only [row_delta,delta,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
  rw [sym j i]
  ring

private theorem lost_coordinate {M : Matrix I} {x z : I→ℝ} (m : minimal M x)
    (sz : live z⊆live x) {i : I} (xi : x i≠0) (zi : z i=0) (b : bad M z) : False := by
  have hi : i∈live x := mem_filter.mpr ⟨mem_univ _,xi⟩
  have nz : i∉live z := by simp [live,zi]
  have sub : live z⊆(live x).erase i := by
    intro k hk
    apply mem_erase.mpr
    exact ⟨fun eq=>nz (eq ▸ hk),sz hk⟩
  have lt := card_lt_card (erase_ssubset hi)
  have le := card_le_card sub
  have ml := m.2 z b
  omega

/-- Two distinct positive coordinates of a minimally supported negative
vector have either a nonpositive mutual coefficient or a strictly positive
two-by-two principal determinant. All comparisons are rational for rational M. -/
theorem compatible (M : Matrix I) (sym : ∀ i j,M i j=M j i)
    (diagonal : ∀ k,0<M k k) {x : I→ℝ} (m : minimal M x) {i j : I}
    (ij : i≠j) (xi : 0<x i) (xj : 0<x j) (b : 0<M i j) :
    (M i j)^2 < M i i*M j j := by
  by_contra! neg
  let u := M i j
  let v := M i i
  let d := delta i j u v
  have up : 0<u := b
  have vp : 0<v := diagonal i
  have di : d i=u := by simp [d,delta,ij]
  have dj : d j= -v := by simp [d,delta,Ne.symm ij]
  have other {k : I} (ni : k≠i) (nj : k≠j) : d k=0 := by simp [d,delta,ni,nj]
  have curvature : pair M d d≤0 := by
    rw [show pair M d d=M i i*u^2-2*M i j*u*v+M j j*v^2 from delta_value M sym i j u v]
    dsimp [u,v]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (diagonal i).le (sub_nonpos.mpr neg)]
  have smaller (t : ℝ) (orient : t*pair M x d≤0)
      (nonneg : ∀ k,0≤x k+t*d k) (drop : I) (old : x drop≠0) (gone : x drop+t*d drop=0) : False := by
    let z := fun k=>x k+t*d k
    have inside : live z⊆live x := by
      intro k hk
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases e : k=i
      · simpa [e] using xi.ne'
      by_cases f : k=j
      · simpa [f] using xj.ne'
      have nz := (mem_filter.mp hk).2
      simpa [z,other e f] using nz
    have h := ray M sym x d t
    have sq := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) curvature
    have below : pair M z z<0 := by
      change pair M (fun i=>x i+t*d i) (fun i=>x i+t*d i)<0
      linarith only [h,sq,orient,m.1.2]
    exact lost_coordinate m inside old gone ⟨nonneg,below⟩
  by_cases slope : 0≤pair M x d
  · let t := -(x i/u)
    have tn : t≤0 := neg_nonpos.mpr (div_nonneg xi.le up.le)
    have gone : x i+t*d i=0 := by rw [di]; dsimp [t]; field_simp
    apply smaller t (mul_nonpos_of_nonpos_of_nonneg tn slope) _ i xi.ne' gone
    intro k
    by_cases eq : k=i
    · rw [eq,gone]
    by_cases ej : k=j
    · rw [ej,dj]
      exact add_nonneg xj.le (mul_nonneg_of_nonpos_of_nonpos tn (neg_nonpos.mpr vp.le))
    simpa [other eq ej] using m.1.1 k
  · let t := x j/v
    have tn : 0≤t := div_nonneg xj.le vp.le
    have gone : x j+t*d j=0 := by rw [dj]; dsimp [t]; field_simp
    apply smaller t (mul_nonpos_of_nonneg_of_nonpos tn (le_of_not_ge slope)) _ j xj.ne' gone
    intro k
    by_cases ej : k=j
    · rw [ej,gone]
    by_cases eq : k=i
    · rw [eq,di]
      exact add_nonneg xi.le (mul_nonneg tn up.le)
    simpa [other eq ej] using m.1.1 k

end FleetHelpers.CopositiveSupport
