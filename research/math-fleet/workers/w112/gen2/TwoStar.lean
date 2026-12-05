import SharedCoface
import CommonApex

/-! The two adjacent-star equality case, including an old shared top simplex. -/
namespace W112.TwoStar

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverChains
open W112.CoverProjection W112.SelectFacets W112.SharedCoface

variable {m p : ℕ}

private theorem grade_boundary {q : ℕ} {f : Face m → ℤ} (hf : Grade (q+1) f) :
    Grade q (bd f) := by
  intro s hs
  have ex : ∃ v ∈ Finset.univ \ s, f (insert v s) ≠ 0 := by
    by_contra! no
    apply hs
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    rw [no v hv,mul_zero]
  obtain ⟨v,hv,nz⟩ := ex
  have size := hf _ nz
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at size
  omega

private theorem grade_comb {q : ℕ} {f g : Face m → ℤ}
    (hf : Grade q f) (hg : Grade q g) (k : ℤ) : Grade q (fun t => f t+k*g t) := by
  intro t nz
  by_cases h : f t=0
  · exact hg t (fun zero => nz (by simp [h,zero]))
  · exact hf t h

/-- When the two distinct marked ridges have only their shared old top as an
incident old coface, one new physical apex column complements the avoiding basis. -/
theorem extend_with_shared_old {X : Family m} (hX : IsComplex X)
    (hd : HasDim X (p+2)) (ac : Acyclic X) {j r s : Face m} {v w : Fin m} (a : Fin m)
    (dr : r.card=p+2) (ds : s.card=p+2) (diff : s≠r)
    (vr : v ∉ r) (ws : w ∉ s) (jr : insert v r=j) (js : insert w s=j)
    (aj : a ∉ j) (old : j ∈ X)
    (onlyR : ∀ b : Fin m, b ∉ r → insert b r ∈ X → insert b r=j)
    (onlyS : ∀ b : Fin m, b ∉ s → insert b s ∈ X → insert b s=j)
    (cover : Covered X {r,s} (p+2)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ t : Face m, t.card=p+2 → t ∈ Y := by
  classical
  let R : Family m := {r,s}
  let F := insert a r
  let O := atom j
  let N := signedApex a r
  have ar : a ∉ r := fun h => aj (jr ▸ Finset.mem_insert_of_mem h)
  have as_ : a ∉ s := fun h => aj (js ▸ Finset.mem_insert_of_mem h)
  have degree (t : Face m) (ht : t ∈ R) : t.card=p+2 := by
    rcases Finset.mem_insert.mp ht with rfl | hs
    · exact dr
    · have eq := Finset.mem_singleton.mp hs
      rw [eq]
      exact ds
  have off (t : Face m) (ht : t ∈ R) : a ∉ t := by
    rcases Finset.mem_insert.mp ht with rfl | hs
    · exact ar
    · have eq := Finset.mem_singleton.mp hs
      rw [eq]
      exact as_
  have rf : r ∈ R := Finset.mem_insert_self _ _
  have sf : s ∈ R := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have sizeJ : j.card=p+3 := by rw [←jr,Finset.card_insert_of_notMem vr,dr]
  have sizeF : F.card=p+3 := by change (insert a r).card=p+3; rw [Finset.card_insert_of_notMem ar,dr]
  have freshF : F ∉ X := fun h => aj ((onlyR a ar h) ▸ Finset.mem_insert_self a r)
  have go : Grade (p+3) O := by
    intro t nz
    by_cases e : j=t
    · exact e ▸ sizeJ
    · exact (nz (by simp [O,atom,e])).elim
  have zeroN (t : Face m) (h : t≠F) : N t=0 := by
    change (if t=F then sgn F a else 0)=0
    exact if_neg h
  have valN : N F=sgn F a := by simp [N,signedApex,F]
  have gn : Grade (p+3) N := by
    intro t nz
    by_cases e : t=F
    · rw [e]
      exact sizeF
    · exact (nz (zeroN t e)).elim
  have oldZero (t : Face m) (ht : t ∉ X) : bd O t=0 := by
    by_contra nz
    have hit : bd (fun q : Face m => if j=q then (1:ℤ) else 0) t≠0 := nz
    obtain ⟨sub,size⟩ := bd_unit_support hit
    exact ht (hX.2 _ old t (Finset.card_pos.mp (by omega)) sub)
  apply (extension_iff_selected_columns hX hd ac).2
  obtain ⟨J,hJ,fresh,coords⟩ := choose_avoiding_columns (by omega : 0<p+2) hX cover
  have kinds {t : Face m} (ht : t ∈ J) : t.card=p+3 ∧ avoids R t :=
    (Finset.mem_filter.mp (hJ ht)).2
  have notJ : F ∉ J := fun h => (kinds h).2 r rf (Finset.subset_insert _ _)
  have silent {u : Face m → ℤ} (hu : Supported J u) (t : Face m) (ht : t ∈ R) : bd u t=0 := by
    unfold bd
    apply Finset.sum_eq_zero
    intro b _
    have out : insert b t ∉ J := fun h => (kinds h).2 t ht (Finset.subset_insert _ _)
    rw [hu _ out,mul_zero]
  refine ⟨insert F J,?_,?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with eq | hj
    · subst t
      exact ⟨sizeF,freshF⟩
    · exact ⟨(kinds hj).1,fresh t hj⟩
  · intro z gz cz
    obtain ⟨c,⟨cr,cs⟩,only⟩ := actual_shared_section vr ws jr js ar as_ diff z
    let d : Face m → ℤ := fun t => (z t+(-c.1)*bd O t)+(-c.2)*bd N t
    have gd : Grade (p+2) d := grade_comb (grade_comb gz (grade_boundary go) _) (grade_boundary gn) _
    have closed (t : Face m) : bd d t=0 := by
      change bd (fun s => (z s+(-c.1)*bd O s)+(-c.2)*bd N s) t=0
      rw [bd_add_mul,bd_add_mul,cz,bd_bd,bd_bd]
      ring
    have van (t : Face m) (ht : t ∈ R) : d t=0 := by
      rcases Finset.mem_insert.mp ht with eq | hs
      · subst t
        change z r+(-c.1)*bd (atom j) r+(-c.2)*bd (signedApex a r) r=0
        linear_combination -cr
      · have eq := Finset.mem_singleton.mp hs
        subst t
        change z s+(-c.1)*bd (atom j) s+(-c.2)*bd (signedApex a r) s=0
        linear_combination -cs
    obtain ⟨f,gf,fill,away⟩ := fill_avoiding_ridges a R degree off d gd closed van
    have supp : Supported (candidates R (p+2)) f := by
      intro t ht
      by_contra nz
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gf t nz,fun q hq sub => nz (away t ⟨q,hq,sub⟩)⟩)
    obtain ⟨h,⟨sh,rep⟩,unique⟩ := coords f supp
    refine ⟨fun t => h t+c.2*N t,⟨?_,?_⟩,?_⟩
    · intro t nz
      by_cases e : t=F
      · subst t
        exact ⟨Finset.mem_insert_self _ _,sizeF⟩
      · have hj : t ∈ J := by
          by_contra no
          exact nz (by simp [sh t no,zeroN t e])
        exact ⟨Finset.mem_insert_of_mem hj,(kinds hj).1⟩
    · intro t ht
      rw [bd_add_mul,rep t ht,fill]
      change (z t+(-c.1)*bd O t+(-c.2)*bd N t)+c.2*bd N t=z t
      rw [oldZero t ht]
      ring
    · rintro u ⟨chain,same⟩
      let b := mask J u
      let q := u F*sgn F a
      have sb : Supported J b := fun t ht => by simp [b,mask,ht]
      have parts : u=fun t => b t+q*N t := by
        funext t
        by_cases e : t=F
        · subst t
          rw [sb F notJ,valN]
          change u F=0+(u F*sgn F a)*sgn F a
          rw [zero_add,mul_assoc,sgn_square,mul_one]
        · by_cases hj : t ∈ J
          · simp [b,mask,hj,zeroN t e]
          · have z0 : u t=0 := by
              by_contra nz
              exact (Finset.mem_insert.mp (chain t nz).1).elim e hj
            simp [sb t hj,zeroN t e,z0]
      have bu (t : Face m) : bd u t=bd b t+q*bd N t := by
        conv => lhs; rw [parts,bd_add_mul]
      obtain ⟨l,lr,ls⟩ := shared_old_ambiguity ac vr ws jr js onlyR onlyS gz
        (grade_boundary (fun t ht => (chain t ht).2)) cz (bd_bd u) (fun t ht => (same t ht).symm)
      have oldr : bd O r=sgn j v := by change bd (atom j) r=sgn j v; rw [←jr]; exact bd_unit_insert r vr
      have olds : bd O s=sgn j w := by change bd (atom j) s=sgn j w; rw [←js]; exact bd_unit_insert s ws
      rw [bu r,silent sb r rf,zero_add] at lr
      rw [bu s,silent sb s sf,zero_add] at ls
      have pair : (l,q)=c := by
        apply only
        constructor
        · change l*bd O r+q*bd N r=z r
          rw [oldr]
          linear_combination -lr
        · change l*bd O s+q*bd N s=z s
          rw [olds]
          linear_combination -ls
      have qc : q=c.2 := congrArg Prod.snd pair
      have eb : b=h := by
        apply unique
        refine ⟨sb,?_⟩
        intro t ht
        have eq := same t ht
        rw [bu,qc] at eq
        rw [fill]
        change bd b t=z t+(-c.1)*bd O t+(-c.2)*bd N t
        rw [oldZero t ht]
        linear_combination eq
      rw [parts,eb,qc]

/-- Two adjacent ridge stars covering all bad cofaces suffice when their joint
is the only possible old incident top. Both possibilities for the joint are included. -/
theorem extend_of_adjacent_stars {X : Family m} (hX : IsComplex X)
    (hd : HasDim X (p+2)) (ac : Acyclic X) {j r s : Face m} {v w : Fin m} (a : Fin m)
    (dr : r.card=p+2) (ds : s.card=p+2) (diff : s≠r)
    (vr : v ∉ r) (ws : w ∉ s) (jr : insert v r=j) (js : insert w s=j)
    (aj : a ∉ j)
    (onlyR : ∀ b : Fin m, b ∉ r → insert b r ∈ X → insert b r=j)
    (onlyS : ∀ b : Fin m, b ∉ s → insert b s ∈ X → insert b s=j)
    (cover : Covered X {r,s} (p+2)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ t : Face m, t.card=p+2 → t ∈ Y := by
  classical
  by_cases old : j ∈ X
  · exact extend_with_shared_old hX hd ac a dr ds diff vr ws jr js aj old onlyR onlyS cover
  · apply W112.CommonApex.extend_of_common_apex hX hd ac a (R:={r,s}) _ _ _ cover
    · intro t ht
      rcases Finset.mem_insert.mp ht with e | h
      · simpa only [e] using dr
      · simpa only [Finset.mem_singleton.mp h] using ds
    · intro t ht
      rcases Finset.mem_insert.mp ht with e | h
      · subst t
        exact fun k => aj (jr ▸ Finset.mem_insert_of_mem k)
      · have e := Finset.mem_singleton.mp h
        subst t
        exact fun k => aj (js ▸ Finset.mem_insert_of_mem k)
    · intro t ht b out present
      rcases Finset.mem_insert.mp ht with e | h
      · subst t
        exact old ((onlyR b out present) ▸ present)
      · have e := Finset.mem_singleton.mp h
        subst t
        exact old ((onlyS b out present) ▸ present)

end W112.TwoStar
