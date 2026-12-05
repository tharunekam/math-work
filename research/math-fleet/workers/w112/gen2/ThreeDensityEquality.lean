import TraceConstant
import GraphCore

/-! Equality in the three-density count is impossible in the registered
complete-lower-layer problem on the original, unsubdivided simplex. -/
namespace W112.ThreeDensityEquality
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies
open W112.TraceSaturation W112.TraceConstant

/-- A nonempty stopping family of missing p-ridges over a complete lower
layer strictly exceeds three times its ambient codimension. -/
theorem strict_cost {m p : ℕ} {Y M : Family m} (hp : 2≤p) (room : 2≤ m-p)
    (ac : Acyclic Y) (lower : ∀ f : Face m,f.card=p-1 → f∈Y)
    (sub : M⊆missing Y p) (stop : Stopping M) (nonempty : M.Nonempty) :
    3*(m-p)<M.card := by
  classical
  by_contra! cap
  obtain ⟨cost,T,dt,_,sharp⟩ := W112.StoppingIncidence.stopping_obstruction hp room ac lower sub stop nonempty
  have three : (M.filter (· ⊆ T)).card=3 := sharp.resolve_right (by omega)
  let F := traces M p T
  let Q := eligible M p T
  let P := pairs M T
  let W := Tᶜ
  have degrees (s : Face m) (hs : s∈M) : s.card=p := (Finset.mem_filter.mp (sub hs)).2.1
  have ds : W.card=m-(p+1) := by simp [W,Finset.card_compl,dt]
  have nonemptyW : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := nonemptyW
  have weak (e : Face m) (he : e∈M) (v : Fin m) (ve : v∉e) :
      ∃t∈M,t≠e ∧ t⊆insert v e := by
    obtain ⟨t,ht,vt,st⟩ := stop e he v ve
    exact ⟨t,ht,fun eq => ve (eq ▸ vt),st⟩
  have tally : (M.filter (· ⊆ T)).card+(∑ w∈W,(F w).card)+P.card≤M.card :=
    layer_tally hp dt degrees
  have budget : (∑w∈W,(F w).card)+P.card≤3*W.card := by omega
  have qCap : Q.card≤3 := marked_card hp dt three
  have minTwo (w : Fin m) (hw : w∈W) : 2≤(F w).card := by
    have bound : (M.filter (· ⊆ T)).card≤2*(F w).card := cover_count hp degrees weak (Finset.mem_compl.mp hw) dt
    omega
  have small (w : Fin m) (hw : w∈W) (size : (F w).card=2) : F w⊆Q := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
      parents_selected hp degrees weak (Finset.mem_compl.mp hw) dt three size hr⟩
  have notAll (r : Face m) (hr : r∈Q) : ¬∀w∈W,r∈F w := by
    intro all_
    obtain ⟨pow,parents⟩ := Finset.mem_filter.mp hr
    obtain ⟨rt,dr⟩ := Finset.mem_powersetCard.mp pow
    obtain ⟨v,vr,old⟩ := no_missing_star hp ac lower dr (by omega)
    by_cases vt : v∈T
    · have parent : insert v r∈(T.powersetCard p).filter (r ⊆ ·) := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset vt rt,by
          rw [Finset.card_insert_of_notMem vr,dr];omega⟩,Finset.subset_insert _ _⟩
      exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mp (parents parent)).1)).2.2 old
    · have child := all_ v (Finset.mem_compl.mpr vt)
      exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mp child).2)).2.2 old
  have unlike (v : Fin m) (hv : v∈W) (w : Fin m) (hw : w∈W) (ne : F v≠F w) : {v,w}∈P :=
    unlike_forces_pair hp dt degrees weak (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hw) ne
  have enough := pattern_cost W F Q P ⟨a,ha⟩ qCap minTwo small notAll unlike
  have tight : M.card≤(M.filter (· ⊆ T)).card+(∑ w∈W,(F w).card)+P.card := by omega
  obtain ⟨few,uniquePair⟩ := saturated hp dt degrees tight
  by_cases constant : ∀w∈W,F w=F a
  · obtain ⟨d,_,dis⟩ := W112.TraceBudget.constant_case ha constant minTwo small notAll budget
    exact exclude_constant hp dt degrees stop (Finset.mem_compl.mp ha) three d dis constant ac lower sub
  · push Not at constant
    obtain ⟨b,hb,bDiff⟩ := constant
    by_cases large : ∃v∈W,2<(F v).card
    · obtain ⟨v,hv,big⟩ := large
      have varies : ∃z∈W,F v≠F z := by
        by_cases same : F v=F a
        · exact ⟨b,hb,fun eq => bDiff (eq.symm.trans same)⟩
        · exact ⟨a,ha,same⟩
      obtain ⟨z,hz,vz⟩ := varies
      obtain ⟨dv,dz,_,dis,_,_⟩ := W112.TraceBudget.mixed_large hv hz vz big minTwo small notAll unlike budget
      change (traces M p T v).card=3 at dv
      change (traces M p T z).card=2 at dz
      exact W112.TraceExceptional.no_disjoint_five hp dt degrees stop (Finset.mem_compl.mp hv)
        (Finset.mem_compl.mp hz) (fun eq => vz (eq ▸ rfl)) (unlike v hv z hz vz) uniquePair dis (by rw [dv,dz])
    · push Not at large
      have two (w : Fin m) (hw : w∈W) : (F w).card=2 := Nat.le_antisymm (large w hw) (minTwo w hw)
      obtain ⟨allPairs,_⟩ := W112.TraceBudget.small_case ha hb (Ne.symm bDiff) two
        (fun w hw => small w hw (two w hw)) qCap notAll unlike budget
      obtain ⟨core,dx,common⟩ := W112.TraceSmall.common_core_of_small hp dt degrees stop three two allPairs few uniquePair
      exact W112.GraphCore.no_rank_two_core hp ac lower sub stop nonempty dx common

/-- The original signed-chain extension at the first hard H2 boundary
value, including all instances with exactly 3(m-p) missing p-faces. -/
theorem extend_at_three_density {m n p : ℕ} {X : Family m} (hp : 2≤p) (pn : p≤n)
    (room : 2≤ m-p) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (lower : ∀ f : Face m,f.card=p-1 → f∈X) (few : (missing X p).card≤3*(m-p)) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m,e.card=p → e∈Y := by
  classical
  let K := Finset.univ.filter (fun Y : Family m => X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image K Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  have shift : p-1+1=p := by omega
  have stop : Stopping (missing Y p) := by
    have st := missing_stops (d:=p-1) hY dy ay (by omega) maximal
    rwa [shift] at st
  have inc : missing Y p ⊆ missing X p := by
    intro s hs
    obtain ⟨ds,out⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun h => out (grow h)⟩
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra absent
  have ne : (missing Y p).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,absent⟩⟩
  have obstacle := strict_cost hp room ay (fun f df => grow (lower f df)) Finset.Subset.rfl stop ne
  exact (not_le_of_gt obstacle) ((Finset.card_le_card inc).trans few)

end W112.ThreeDensityEquality
