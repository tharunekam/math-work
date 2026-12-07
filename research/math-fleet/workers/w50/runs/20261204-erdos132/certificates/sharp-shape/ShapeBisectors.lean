import ShapeCircumcenter

noncomputable section
open scoped Classical

namespace Erdos132.ShapeBisectors

open ShapeField (Site lengthSq rationalOver squareClosed)

def bis (p q : Site) : Set Site := {z | lengthSq z p=lengthSq z q}

def mid (p q : Site) : Site := ((p.1+q.1)/2,(p.2+q.2)/2)

def transverse (p q : Site) : Site :=
  ((mid p q).1-(q.2-p.2),(mid p q).2+(q.1-p.1))

theorem length_symm (p q : Site) : lengthSq p q=lengthSq q p := by dsimp [lengthSq];ring

theorem mid_mem (p q : Site) : mid p q∈bis p q := by
  change lengthSq (mid p q) p=lengthSq (mid p q) q
  dsimp [mid,lengthSq]
  ring

theorem transverse_mem (p q : Site) : transverse p q∈bis p q := by
  change lengthSq (transverse p q) p=lengthSq (transverse p q) q
  dsimp [transverse,mid,lengthSq]
  ring

theorem anchors_differ {p q : Site} (apart : p≠q) : mid p q≠transverse p q := by
  intro eq
  have h := congrArg Prod.fst eq
  have k := congrArg Prod.snd eq
  dsimp [transverse,mid] at h k
  exact apart (Prod.ext (by linarith) (by linarith))

theorem shared_endpoint {x u v : Site} (same : bis x u=bis x v) : u=v := by
  have h : mid x u∈bis x v := by rw [←same];exact mid_mem x u
  have k : mid x v∈bis x u := by rw [same];exact mid_mem x v
  change lengthSq (mid x u) x=lengthSq (mid x u) v at h
  change lengthSq (mid x v) x=lengthSq (mid x v) u at k
  have zero : (u.1-v.1)^2+(u.2-v.2)^2=0 := by
    dsimp [mid,lengthSq] at h k
    linear_combination -h-k
  apply Prod.ext
  · by_contra ne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne), sq_nonneg (u.2-v.2)]
  · by_contra ne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne), sq_nonneg (u.1-v.1)]

theorem bis_comm (p q : Site) : bis p q=bis q p := by ext z;exact eq_comm

private theorem squaredKnown {K : Subfield ℝ} {p q : Site}
    (hp : rationalOver K p) (hq : rationalOver K q) : lengthSq p q∈K :=
  K.add_mem (K.pow_mem (K.sub_mem hp.1 hq.1) 2) (K.pow_mem (K.sub_mem hp.2 hq.2) 2)

theorem fresh_bisector {K : Subfield ℝ} (closed : squareClosed K) {x p q s : Site}
    (fresh : ¬rationalOver K x) (hp : rationalOver K p) (hq : rationalOver K q)
    (hs : rationalOver K s) (apart : p≠q) : bis p q≠bis s x := by
  intro same
  have tK : (2:ℝ)∈K := by exact_mod_cast K.natCast_mem 2
  have hm : rationalOver K (mid p q) :=
    ⟨K.div_mem (K.add_mem hp.1 hq.1) tK,K.div_mem (K.add_mem hp.2 hq.2) tK⟩
  have ht : rationalOver K (transverse p q) :=
    ⟨K.sub_mem hm.1 (K.sub_mem hq.2 hp.2),K.add_mem hm.2 (K.sub_mem hq.1 hp.1)⟩
  have eqM : lengthSq (mid p q) s=lengthSq (mid p q) x := by
    change mid p q∈bis s x
    rw [←same]
    exact mid_mem p q
  have eqT : lengthSq (transverse p q) s=lengthSq (transverse p q) x := by
    change transverse p q∈bis s x
    rw [←same]
    exact transverse_mem p q
  have oldM : lengthSq x (mid p q)∈K := by rw [length_symm x _,←eqM];exact squaredKnown hm hs
  have oldT : lengthSq x (transverse p q)∈K := by rw [length_symm x _,←eqT];exact squaredKnown ht hs
  exact ShapeField.no_two_old closed fresh hm ht (anchors_differ apart) oldM oldT

private theorem proportional {a b c d u v : ℝ} (ab : a≠0∨b≠0)
    (det : a*d-b*c=0) (eq : a*u+b*v=0) : c*u+d*v=0 := by
  rcases ab with firstNZ | secondNZ
  · have prod : a*(c*u+d*v)=0 := by linear_combination c*eq+v*det
    exact (mul_eq_zero.mp prod).resolve_left firstNZ
  · have prod : b*(c*u+d*v)=0 := by linear_combination d*eq-u*det
    exact (mul_eq_zero.mp prod).resolve_left secondNZ

/-- Two genuinely different known lines having a common point determine
the coordinates of their intersection over the same field. -/
theorem line_meet {K : Subfield ℝ} {a b c d h k : ℝ} {x : Site}
    (ha : a∈K) (hb : b∈K) (hc : c∈K) (hd : d∈K) (hh : h∈K) (hk : k∈K)
    (ab : a≠0∨b≠0) (cd : c≠0∨d≠0)
    (different : {z : Site | a*z.1+b*z.2=h}≠{z : Site | c*z.1+d*z.2=k})
    (row1 : a*x.1+b*x.2=h) (row2 : c*x.1+d*x.2=k) : rationalOver K x := by
  have nonzero : a*d-b*c≠0 := by
    intro bad
    apply different
    ext z
    change (a*z.1+b*z.2=h) ↔ (c*z.1+d*z.2=k)
    constructor
    · intro e
      have eq : a*(z.1-x.1)+b*(z.2-x.2)=0 := by linear_combination e-row1
      have qq := proportional ab bad eq
      linear_combination qq+row2
    · intro e
      have eq : c*(z.1-x.1)+d*(z.2-x.2)=0 := by linear_combination e-row2
      have back : c*b-d*a=0 := by linear_combination -bad
      have qq := proportional cd back eq
      linear_combination qq+row1
  have DK := K.sub_mem (K.mul_mem ha hd) (K.mul_mem hb hc)
  have X : x.1=(h*d-k*b)/(a*d-b*c) := by
    apply (eq_div_iff_mul_eq nonzero).mpr
    linear_combination d*row1-b*row2
  have Y : x.2=(a*k-c*h)/(a*d-b*c) := by
    apply (eq_div_iff_mul_eq nonzero).mpr
    linear_combination a*row2-c*row1
  constructor
  · rw [X]
    exact K.div_mem (K.sub_mem (K.mul_mem hh hd) (K.mul_mem hk hb)) DK
  · rw [Y]
    exact K.div_mem (K.sub_mem (K.mul_mem ha hk) (K.mul_mem hc hh)) DK


def cx (p q : Site) : ℝ := 2*(q.1-p.1)
def cy (p q : Site) : ℝ := 2*(q.2-p.2)
def rhs (p q : Site) : ℝ := (q.1^2+q.2^2)-(p.1^2+p.2^2)

theorem bis_repr (p q : Site) :
    bis p q={z | cx p q*z.1+cy p q*z.2=rhs p q} := by
  ext z
  change (lengthSq z p=lengthSq z q) ↔ _
  dsimp [lengthSq,cx,cy,rhs]
  constructor <;> intro eq <;> linear_combination eq

private theorem coeff_known {K : Subfield ℝ} {p q : Site}
    (hp : rationalOver K p) (hq : rationalOver K q) :
    cx p q∈K ∧ cy p q∈K ∧ rhs p q∈K := by
  have two : (2:ℝ)∈K := by exact_mod_cast K.natCast_mem 2
  exact ⟨K.mul_mem two (K.sub_mem hq.1 hp.1),K.mul_mem two (K.sub_mem hq.2 hp.2),
    K.sub_mem (K.add_mem (K.pow_mem hq.1 2) (K.pow_mem hq.2 2))
      (K.add_mem (K.pow_mem hp.1 2) (K.pow_mem hp.2 2))⟩

private theorem coeff_nonzero {p q : Site} (ne : p≠q) : cx p q≠0∨cy p q≠0 := by
  by_contra bad
  push_neg at bad
  obtain ⟨h,k⟩ := bad
  dsimp [cx,cy] at h k
  exact ne (Prod.ext (by linarith) (by linarith))

/-- A site outside the known field lies on at most one distinct old bisector. -/
theorem single_line {K : Subfield ℝ} {x p q r s : Site} (fresh : ¬rationalOver K x)
    (hp : rationalOver K p) (hq : rationalOver K q) (hr : rationalOver K r)
    (hs : rationalOver K s) (pq : p≠q) (rs : r≠s)
    (h : x∈bis p q) (k : x∈bis r s) : bis p q=bis r s := by
  by_contra different
  have abc := coeff_known hp hq
  have defc := coeff_known hr hs
  rw [bis_repr] at h k
  rw [bis_repr p q,bis_repr r s] at different
  exact fresh (line_meet abc.1 abc.2.1 defc.1 defc.2.1 abc.2.2 defc.2.2
    (coeff_nonzero pq) (coeff_nonzero rs) different h k)

def Unique (A : Finset Site) : Prop :=
  ∀ p∈A, ∀ q∈A, ∀ r∈A, ∀ s∈A, p≠q → r≠s → bis p q=bis r s →
    (p=r ∧ q=s) ∨ (p=s ∧ q=r)

private theorem orient {A : Finset Site} {x p q : Site}
    (hp : p∈insert x A) (hq : q∈insert x A) (pq : p≠q) :
    (p∈A ∧ q∈A) ∨ (p=x ∧ q∈A) ∨ (p∈A ∧ q=x) := by
  classical
  rcases Finset.mem_insert.mp hp with pe | po <;> rcases Finset.mem_insert.mp hq with qe | qo
  · exact False.elim (pq (pe.trans qe.symm))
  · exact Or.inr (Or.inl ⟨pe,qo⟩)
  · exact Or.inr (Or.inr ⟨po,qe⟩)
  · exact Or.inl ⟨po,qo⟩

theorem preserve {A : Finset Site} {K : Subfield ℝ} {x : Site} (closed : squareClosed K)
    (known : ∀p∈A,rationalOver K p) (fresh : ¬rationalOver K x) (old : Unique A) :
    Unique (insert x A) := by
  classical
  intro p hp q hq r hr s hs pq rs eq
  rcases orient hp hq pq with ⟨po,qo⟩|⟨px,qo⟩|⟨po,qx⟩ <;>
    rcases orient hr hs rs with ⟨ro,so⟩|⟨rx,so⟩|⟨ro,sx⟩
  all_goals try subst p
  all_goals try subst q
  all_goals try subst r
  all_goals try subst s
  · exact old p po q qo r ro s so pq rs eq
  · exact False.elim ((fresh_bisector closed fresh (known p po) (known q qo) (known s so) pq)
      (eq.trans (bis_comm x s)))
  · exact False.elim ((fresh_bisector closed fresh (known p po) (known q qo) (known r ro) pq) eq)
  · exact False.elim ((fresh_bisector closed fresh (known r ro) (known s so) (known q qo) rs)
      (eq.symm.trans (bis_comm x q)))
  · exact Or.inl ⟨rfl,shared_endpoint eq⟩
  · exact Or.inr ⟨rfl,shared_endpoint (eq.trans (bis_comm r x))⟩
  · exact False.elim ((fresh_bisector closed fresh (known r ro) (known s so) (known p po) rs)
      eq.symm)
  · exact Or.inr ⟨shared_endpoint ((bis_comm x p).trans eq),rfl⟩
  · exact Or.inl ⟨shared_endpoint (((bis_comm x p).trans eq).trans (bis_comm r x)),rfl⟩

#print axioms single_line
#print axioms preserve

#print axioms shared_endpoint
#print axioms fresh_bisector
#print axioms line_meet

end Erdos132.ShapeBisectors
