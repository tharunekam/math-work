import ThreeUnmatchedAntipodalSingle
import SecondDistanceCore

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

variable {S T : Finset Plane} {O : Plane} {D : ℝ} {m : ℕ}

private theorem insert_degree_bound (A : Finset Plane) (p : Plane) (outside : p∉A) (c : ℝ) (pos : 0<c) :
    pairMultiplicity (insert p A) c ≤ pairMultiplicity A c+(A.filter (fun z=>dist p z=c)).card := by
  classical
  let R := fun x y : Plane=>dist x y=c
  have symm (x y : Plane) (h : R x y) : R y x := (dist_comm y x).trans h
  have same : Erdos132.SecondDistanceCore.neighbors R (insert p A) p=A.filter (fun z=>dist p z=c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨member,hit⟩ := mem_filter.mp hz
      rcases mem_insert.mp member with eq|inA
      · have self : dist p p=c := eq ▸ hit
        rw [dist_self] at self
        exact (pos.ne self).elim
      · exact mem_filter.mpr ⟨inA,hit⟩
    · intro hz
      obtain ⟨inA,hit⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_insert_of_mem inA,hit⟩
  have bound := Erdos132.SecondDistanceCore.erase_arcs_le R symm (insert p A) p
  rw [erase_insert outside,same] at bound
  change (Erdos132.SecondDistanceCore.arcs R (insert p A)).card/2 ≤
    (Erdos132.SecondDistanceCore.arcs R A).card/2+(A.filter (fun z=>dist p z=c)).card
  omega

/-- If both uncovered vertices occur, one is the center and the other lies
on the circle. For some short color both together add at most two pairs to
the fully diameter-covered remaining configuration. -/
theorem AntipodalCore.not_two_free (H : AntipodalCore S T O D m) (many : 5≤m)
    (size : S.card=2*m+3) (abundant : ∀c∈(spectrum S).erase D,S.card<pairMultiplicity S c)
    (os : O∈S) (ofree : ∀z∈S,dist O z≠D)
    {w : Plane} (ws : w∈S) (wf : ∀z∈S,dist w z≠D) (wo : w≠O) : False := by
  classical
  let Z := (S.erase O).erase w
  have wE : w∈S.erase O := mem_erase.mpr ⟨wo,ws⟩
  have fullZ : insert w Z=S.erase O := insert_erase wE
  have full : insert O (insert w Z)=S := by rw [fullZ,insert_erase os]
  have zs : Z⊆S := fun ⦃z⦄ hz=>(mem_erase.mp (mem_erase.mp hz).2).2
  have tz : T⊆Z := by
    intro z hz
    obtain ⟨q,hq,e⟩ := H.covered z hz
    have zw : z≠w := fun eq=>wf q (H.subset hq) (eq ▸ e)
    have zo : z≠O := fun eq=>ofree q (H.subset hq) (eq ▸ e)
    exact mem_erase.mpr ⟨zw,mem_erase.mpr ⟨zo,H.subset hz⟩⟩
  have cardZ : Z.card=2*m+1 := by
    dsimp only [Z]
    rw [card_erase_of_mem wE,card_erase_of_mem os,size]
    omega
  have rest : (Z\T).card=1 := by rw [card_sdiff_of_subset tz,cardZ,H.cardinality]; omega
  obtain ⟨v,only⟩ := card_eq_one.mp rest
  have split (z : Plane) (hz : z∈Z) : z∈T ∨ z=v := by
    by_cases t : z∈T
    · exact Or.inl t
    · have h : z∈Z\T := mem_sdiff.mpr ⟨hz,t⟩
      exact Or.inr (mem_singleton.mp (only ▸ h))
  have cov (z : Plane) (hz : z∈Z) : ∃q∈Z,dist z q=D := by
    obtain ⟨zw,ze⟩ := mem_erase.mp hz
    obtain ⟨zo,zS⟩ := mem_erase.mp ze
    have existsQ : ∃q∈S,dist z q=D := by
      by_contra! none
      exact zw (H.free_unique_off_center (by omega) zS ws none wf zo wo)
    obtain ⟨q,hq,e⟩ := existsQ
    have qw : q≠w := fun eq=>wf z zS ((dist_comm _ _).trans (eq ▸ e))
    have qo : q≠O := fun eq=>ofree z zS ((dist_comm _ _).trans (eq ▸ e))
    exact ⟨q,mem_erase.mpr ⟨qw,mem_erase.mpr ⟨qo,hq⟩⟩,e⟩
  let F : Finset ℝ := {D/2,dist O w,dist O v,dist w v}
  have small : F.card≤4 := by
    have a := card_insert_le (D/2) ({dist O w,dist O v,dist w v} : Finset ℝ)
    have b := card_insert_le (dist O w) ({dist O v,dist w v} : Finset ℝ)
    have e := card_insert_le (dist O v) ({dist w v} : Finset ℝ)
    rw [card_singleton] at e
    dsimp only [F]
    omega
  obtain ⟨c,hc,good⟩ : ∃c∈(spectrum S).erase D,c∉F := by
    by_contra! all
    have sub : (spectrum S).erase D⊆F := fun c hc=>all c hc
    have h := card_le_card sub
    rw [H.short_count] at h
    omega
  have excluded : c≠D/2 ∧ c≠dist O w ∧ c≠dist O v ∧ c≠dist w v := by
    simpa [F] using good
  have inT : c∈spectrum T := H.same.symm ▸ (mem_erase.mp hc).2
  have rz : c∈rareDistances Z := by
    rw [Erdos132.DiametralSites.rare_eq_spectrum (fun z hz q hq=>H.upper z (zs hz) q (zs hq)) cov]
    exact matching_spectrum_mono tz inT
  have base := (mem_filter.mp rz).2.2
  have rowW : ((Z.filter (fun z=>dist w z=c))).card≤2 := by
    let row := T.filter (fun z=>dist z w^2=c^2)
    have inc : (Z.filter (fun z=>dist w z=c))⊆row := by
      intro z hz
      obtain ⟨zZ,e⟩ := mem_filter.mp hz
      rcases split z zZ with zT|eq
      · exact mem_filter.mpr ⟨zT,congrArg (fun b : ℝ=>b^2) ((dist_comm _ _).trans e)⟩
      · exact (excluded.2.2.2 ((eq ▸ e).symm)).elim
    exact (card_le_card inc).trans (circle_fiber_le_two T O w (D/2) (c^2) wo H.circle)
  have rowO : (insert w Z).filter (fun z=>dist O z=c)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨member,e⟩ := mem_filter.mp hz
    rcases mem_insert.mp member with eq|zZ
    · exact excluded.2.1 ((eq ▸ e).symm)
    · rcases split z zZ with zT|eq
      · exact excluded.1 (e.symm.trans ((dist_comm O z).trans (H.circle z zT)))
      · exact excluded.2.2.1 ((eq ▸ e).symm)
  have cp := Erdos132.CollinearRare.realized_pos (mem_erase.mp hc).2
  have wout : w∉Z := fun h=>(mem_erase.mp h).1 rfl
  have oout : O∉insert w Z := by rw [fullZ]; exact fun h=>(mem_erase.mp h).1 rfl
  have wbound := insert_degree_bound Z w wout c cp
  have obound := insert_degree_bound (insert w Z) O oout c cp
  rw [full,rowO,card_empty,Nat.add_zero] at obound
  have high := abundant c hc
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.not_two_free
