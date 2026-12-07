import ReflectionAxisRare
import ReflectionFourRare

namespace Erdos132.ReflectionShapeRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open scoped Classical BigOperators

/-- Complete canonical estimate for a uniformly changed reflection star. Every
noncentral off-axis site is a leaf, and every edge of a marked length is a spoke. -/
theorem star {A B : Finset Plane} (c : Plane) (M : Finset ℝ) (h : ℝ)
    (hn : 2≤A.card) (sub : B⊆A) (line : Collinear ℝ (B : Set Plane))
    (hc : c∈A) (out : c∉B) (cy : c 1≠0)
    (leaf : ∀ z∈A \ B, z≠c → dist c z∈M)
    (realized : ∀ d∈M, ∃ z∈A, c≠z ∧ dist c z=d)
    (spoke : ∀ e∈A.offDiag, dist e.1 e.2∈M → e.1=c ∨ e.2=c)
    (scaled : ∀ z∈A, dist c z∈M → sqDist (ReflectionStarRare.flip c) z=h*dist c z^2) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  have marks : M⊆rareDistances A := by
    intro d hd
    obtain ⟨a,ha,ne,eq⟩ := realized d hd
    apply (ReflectionStarRare.star (h:=h) hn hc ha ne eq cy ?_ ?_).2
    · intro e he ed
      exact spoke e he (ed.symm ▸ hd)
    · intro z hz zd
      simpa only [zd] using scaled z hz (zd.symm ▸ hd)
  have frozen (e : Plane × Plane) (he : e∈B.offDiag) (hm : dist e.1 e.2∈M) : False := by
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
    rcases spoke e (mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩) hm with hu|hv
    · exact out (hu ▸ hx)
    · exact out (hv ▸ hy)
  let O := (A \ B).erase c
  have image (z : Plane) (hz : z∈O) : dist c z∈M := by
    obtain ⟨zc,zout⟩ := mem_erase.mp hz
    exact leaf z zout zc
  have fibers (d : ℝ) (hd : d∈M) : (O.filter (fun z => dist c z=d)).card≤2 := by
    obtain ⟨a,ha,ne,eq⟩ := realized d hd
    apply le_trans (Finset.card_le_card (t:={a,ReflectionStarRare.partner c a}) ?_) Finset.card_le_two
    intro z hz
    obtain ⟨zO,zd⟩ := mem_filter.mp hz
    have za := (mem_sdiff.mp (mem_erase.mp zO).2).1
    have old : sqDist c z=sqDist c a := by simp only [sqDist,zd,eq]
    have znew := scaled z za (zd.symm ▸ hd)
    have anew := scaled a ha (eq.symm ▸ hd)
    rw [zd] at znew
    rw [eq] at anew
    simpa only [mem_insert,mem_singleton] using ReflectionStarRare.equal_ranges cy old (znew.trans anew.symm)
  have oc : O.card≤2*M.card := calc
    O.card = ∑ d∈M,(O.filter (fun z => dist c z=d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      exact image
    _ ≤ ∑ _d∈M, 2 := Finset.sum_le_sum fibers
    _ = 2*M.card := by simp [Nat.mul_comm]
  have ec : O.card+1=(A \ B).card := Finset.card_erase_add_one (mem_sdiff.mpr ⟨hc,out⟩)
  exact ReflectionAxisRare.quarter hn sub line marks frozen (by omega)

/-- Complete canonical estimate for a two-by-two reflection. At least two marked
lengths occur among its four pairs, since a triple of equal cross lengths is
impossible. The remaining sites are on the collinear axis. -/
theorem four {A B : Finset Plane} {p q a b : Plane} (M : Finset ℝ) (k : ℝ)
    (hn : 2≤A.card) (sub : B⊆A) (line : Collinear ℝ (B : Set Plane))
    (out : A \ B ⊆ {p,q,a,b}) (pout : p∉B) (qout : q∉B)
    (kp : k≠0) (py : p 1≠0) (qy : q 1≠0) (ay : a 1≠0) (by' : b 1≠0)
    (pq : p≠q) (ab : a≠b)
    (scaled : ∀ u∈({p,q} : Finset Plane), ∀ v∈({a,b} : Finset Plane), k*sqDist u v=4*u 1*v 1)
    (all : ∀ u∈({p,q} : Finset Plane), ∀ v∈({a,b} : Finset Plane), dist u v∈M)
    (realized : ∀ d∈M, ∃ e∈A.offDiag, dist e.1 e.2=d)
    (cover : ∀ e∈A.offDiag, dist e.1 e.2∈M →
      ∃ i, e=ReflectionFourRare.cross p q a b i ∨ e.swap=ReflectionFourRare.cross p q a b i) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  have rare : M⊆rareDistances A := by
    intro d hd
    obtain ⟨e,he,ed⟩ := realized d hd
    apply (ReflectionFourRare.four hn kp py qy ay by' pq ab scaled ?_ he ed).2
    intro f hf fd
    exact cover f hf (fd.symm ▸ hd)
  have cross_out (i : Fin 4) : (ReflectionFourRare.cross p q a b i).1∉B := by
    fin_cases i <;> first | exact pout | exact qout
  have frozen (e : Plane × Plane) (he : e∈B.offDiag) (hm : dist e.1 e.2∈M) : False := by
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
    obtain ⟨i,equal|equal⟩ := cover e (mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩) hm
    · exact cross_out i (equal ▸ hx)
    · apply cross_out i
      rw [←equal]
      exact hy
  have diff : dist p a≠dist p b ∨ dist p a≠dist q a := by
    by_contra! both
    apply ReflectionFourRare.no_three (t:=sqDist p a) kp py ay pq ab
      (scaled p (by simp) a (by simp)) (scaled p (by simp) b (by simp))
      (scaled q (by simp) a (by simp)) (scaled q (by simp) b (by simp)) rfl
    · simp only [sqDist,both.1]
    · simp only [sqDist,both.2]
  have tM : 1<M.card := by
    apply Finset.one_lt_card.mpr
    rcases diff with d|d
    · exact ⟨dist p a,all p (by simp) a (by simp),dist p b,all p (by simp) b (by simp),d⟩
    · exact ⟨dist p a,all p (by simp) a (by simp),dist q a,all q (by simp) a (by simp),d⟩
  have h₁ := Finset.card_insert_le p ({q,a,b} : Finset Plane)
  have h₂ := Finset.card_insert_le q ({a,b} : Finset Plane)
  have h₃ : ({a,b} : Finset Plane).card≤2 := Finset.card_le_two
  have exterior := Finset.card_le_card out
  exact ReflectionAxisRare.quarter hn sub line rare frozen (by omega)

end Erdos132.ReflectionShapeRare
#print axioms Erdos132.ReflectionShapeRare.star
#print axioms Erdos132.ReflectionShapeRare.four
