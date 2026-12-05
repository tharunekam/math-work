import SecondWeightInterface
import CoverBound
import TwoStar
import MaximalObstruction

/-! From a finite binary support classification to the full conditional
acyclic extension on the registered vertex set, without lower assumptions. -/
namespace W112.SecondWeight

open OMA.S_mo_364725 OMA.R_mo_364725_R2
open W112.CoverProjection W112.Quantitative

variable {m n : ℕ}

private theorem absent_eq (X : Family m) (t : Face m) :
    W112.CoverProjection.absent X n t=W112.LocalCompletion.absent X n t := by
  ext q
  simp [W112.LocalCompletion.absent,W112.CoverProjection.absent,and_assoc]

private theorem bad_eq (X : Family m) (n : ℕ) :
    badCofaces X n=Finset.univ.filter (fun t : Face m => t.card=n+1 ∧
      3 ≤ (W112.CoverProjection.absent X n t).card) := by
  ext t
  simp only [badCofaces,Finset.mem_filter,absent_eq]

private theorem in_bad {X : Family m} {t : Face m} :
    t ∈ badCofaces X n ↔ t.card=n+1 ∧ 3 ≤ (W112.CoverProjection.absent X n t).card := by
  rw [bad_eq]
  simp

private theorem vertex_of_joint {q j : Face m} (dq : q.card=n) (dj : j.card=n+1) (sub : q ⊆ j) :
    ∃ v : Fin m, v ∉ q ∧ insert v q=j := by
  have room : 0<(j \ q).card := by rw [Finset.card_sdiff_of_subset sub,dj,dq]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp room
  obtain ⟨vj,off⟩ := Finset.mem_sdiff.mp hv
  exact ⟨v,off,Finset.eq_of_subset_of_card_le (Finset.insert_subset vj sub)
    (by rw [Finset.card_insert_of_notMem off,dq,dj])⟩

/-- With the finite second-weight classification supplied, the registered
complex has a same-vertex, integral-acyclic extension for up to 2(m−n)−2
bad cofaces. Dimensions one and all small codimensions are included. -/
theorem registered_extension_of_second_weight {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X) (ac : Acyclic X)
    (classification : Classification m n) (few : (badCofaces X n).card ≤ 2*(m-n)-2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ t : Face m, t.card=n → t ∈ Y := by
  classical
  by_cases small : m ≤ n+3
  · exact small_codimension_extension small hn hX hd ac
  by_cases one : n=1
  · subst n
    exact dimension_one X hX hd verts ac
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, n=p+2 := ⟨n-2,by omega⟩
  rcases W112.MaximalObstruction.extension_or_odd_obstruction (by omega) hX hd ac with
    done_ | ⟨W,_,missing,nonempty,inclusion⟩
  · exact done_
  have bound := (Finset.card_le_card inclusion).trans few
  rcases classification W (fun q hq => (missing q hq).1) nonempty bound with
    ⟨r,dr,shape⟩ | ⟨r,s,dr,ds,diff,dj,weight,shape⟩
  · apply W112.CoverBound.extend_of_full_bad_star hn hX hd verts ac r dr
    · intro v off
      have mem : insert v r ∈ star (p+2) r := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem off,dr],Finset.subset_insert _ _⟩
      exact (in_bad.mp (inclusion (shape.symm ▸ mem))).2
    · rw [←bad_eq]
      omega
  · have exactD : W112.oddCofaces (p+2) W=badCofaces X (p+2) :=
      Finset.eq_of_subset_of_card_le inclusion (by omega)
    let j := r ∪ s
    obtain ⟨v,vr,jr⟩ := vertex_of_joint dr dj (show r ⊆ r ∪ s from fun _ h => Finset.mem_union_left _ h)
    obtain ⟨w,ws,js⟩ := vertex_of_joint ds dj (show s ⊆ r ∪ s from fun _ h => Finset.mem_union_right _ h)
    have room : 0<jᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]
      change 0 < m-(r ∪ s).card
      rw [dj]
      omega
    obtain ⟨a,off⟩ := Finset.card_pos.mp room
    have oldGood (t : Face m) (old : t ∈ X) : t ∉ badCofaces X (p+2) := by
      intro bad
      have big := (in_bad.mp bad).2
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0<(W112.CoverProjection.absent X (p+2) t).card)
      obtain ⟨size,miss,sub⟩ := (Finset.mem_filter.mp hq).2
      exact miss (hX.2 t old q (Finset.card_pos.mp (by omega)) sub)
    have paired (t : Face m) (size : t.card=(p+2)+1) (old : t ∈ X) : r ⊆ t ↔ s ⊆ t := by
      have no := oldGood t old
      rw [←exactD,shape] at no
      constructor
      · intro rt
        by_contra ns
        apply no
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,rt⟩,fun h => ns (Finset.mem_filter.mp h).2.2⟩)
      · intro st
        by_contra nr
        apply no
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,st⟩,fun h => nr (Finset.mem_filter.mp h).2.2⟩)
    apply W112.TwoStar.extend_of_adjacent_stars hX hd ac a dr ds diff.symm vr ws jr js (Finset.mem_compl.mp off)
    · intro b out old
      have size : (insert b r).card=(p+2)+1 := by rw [Finset.card_insert_of_notMem out,dr]
      have rt : r ⊆ insert b r := Finset.subset_insert _ _
      exact (Finset.eq_of_subset_of_card_le (Finset.union_subset rt ((paired _ size old).mp rt))
        (by rw [size,dj])).symm
    · intro b out old
      have size : (insert b s).card=(p+2)+1 := by rw [Finset.card_insert_of_notMem out,ds]
      have st : s ⊆ insert b s := Finset.subset_insert _ _
      exact (Finset.eq_of_subset_of_card_le (Finset.union_subset ((paired _ size old).mpr st) st)
        (by rw [size,dj])).symm
    · intro t size many
      have mem := in_bad.mpr ⟨size,many⟩
      rw [←exactD,shape] at mem
      rcases Finset.mem_union.mp mem with x | y
      · exact ⟨r,Finset.mem_insert_self _ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp x).1).2.2⟩
      · exact ⟨s,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp y).1).2.2⟩

end W112.SecondWeight
