import FleetHelpers.CodegreeSpectrumTwelve
import FleetHelpers.RootLinkCover
import FleetHelpers.NineRootLoss
import FleetHelpers.SixInTen

namespace FleetHelpers.NineOnTwelve
open Finset FleetHelpers
open FleetHelpers.TwelveRootLinks FleetHelpers.NineRootLoss
open FleetHelpers.PairStarRestoration FleetHelpers.MarkedExtremalEnvelope

theorem forbid (F : TwelveRootLinks.Family) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (marked : (coedges F 0 1).card=9)
    (size : F.card=134) : False := by
  classical
  have stars : (starSet F).card=9 := (starCard F u).trans marked
  obtain ⟨w,off⟩ : ∃ w : Fin 10,w∉starSet F := by
    by_contra! allIn
    have eq : starSet F=univ := by ext i; simp [allIn i]
    rw [eq] at stars
    norm_num at stars
  have same : starSet F=W w := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun eq => off (eq ▸ hx),mem_univ _⟩
    · rw [(geometry w).2.2.2.1,stars]
  have budget := cost F safe w same
  obtain ⟨D,offD,paid,meets⟩ := coverSet F safe w
  have uf := uniformCore F
  have sf := safeCore F safe
  have oldCap := (ordinaryBound _ uf sf).trans FleetHelpers.extremal_ten_upper
  have parts := decomposition F u
  let ell := 54-((link F 0).card+(link F 1).card)
  have edges : (core F).card=71+ell := by dsimp [ell]; omega
  have price : D.card≤ell := by dsimp [ell]; omega
  have bound := RootLinkCover.oldUpper ell (core F) w uf sf D offD price meets
  rw [SmallOrders.extremal_nine] at bound
  obtain ⟨Y,outY,sy,miss,_⟩ := RootLinkCover.complementWitness ell (core F) w uf D offD price meets
  have cases : ell=0 ∨ ell=1 ∨ ell=2 ∨ ell=3 ∨ ell=4 := by omega
  rcases cases with z|z|z|z|z <;> rw [z] at edges bound sy
  · norm_num [Nat.choose] at bound
    omega
  · norm_num [Nat.choose] at bound
    omega
  · norm_num [Nat.choose] at bound
    omega
  · have m : (core F).card=74 := edges
    have y6 : Y.card=6 := sy
    obtain ⟨T,hT,hw,th⟩ := SixInTen.seventyFour (core F) uf sf m w Y
      (mem_powersetCard.mpr ⟨subset_univ _,y6⟩) outY
    exact miss T hT hw th
  · have m : (core F).card=75 := edges
    have y5 : Y.card=5 := sy
    obtain ⟨T,hT,hw,th⟩ := TenMaximumLinks.seventyFive (core F) uf sf m w Y
      (mem_powersetCard.mpr ⟨subset_univ _,y5⟩) outY
    exact miss T hT hw th

theorem upperNine : CodegreeSpectrumTwelve.atTwelve 9≤133 := by
  classical
  have previous := CodegreeSpectrumTwelve.delete 9
  norm_num [CodegreeSpectrumEleven.value] at previous
  have max : CodegreeSpectrumTwelve.atTwelve 9≤134 := by omega
  unfold CodegreeSpectrumTwelve.atTwelve prescribedAt Hypergraph.extremalNumber
  apply sup_le
  intro F hf
  obtain ⟨allowed,safe,count⟩ := mem_filter.mp hf
  have u : F.IsUniform 3 := fun _ h => (mem_powersetCard.mp (mem_powerset.mp allowed h)).2
  have sm := witnessBound F u safe 0 1
  rw [count] at sm
  change F.card≤CodegreeSpectrumTwelve.atTwelve 9 at sm
  have not134 := forbid F u safe count
  omega

theorem entireSpectrum (c : Nat) : CodegreeSpectrumTwelve.atTwelve c=CodegreeSpectrumTwelve.value c :=
  CodegreeSpectrumTwelve.exactFromNine upperNine c

#print axioms forbid
#print axioms upperNine
#print axioms entireSpectrum
end FleetHelpers.NineOnTwelve
