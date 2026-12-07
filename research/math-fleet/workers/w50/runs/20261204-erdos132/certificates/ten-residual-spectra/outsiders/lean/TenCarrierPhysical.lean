import TenCarrierCounts
import PatternMultiplicity

namespace Erdos132.TenResidualExtensions
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PatternRestriction (label Colouring)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def Carrier.paint (c : Carrier) (m : Nat) :
    Colouring (c.selected m).length 8 :=
  fun i j => Fin.ofNat 8 (c.hue (c.selected m)[i.val] (c.selected m)[j.val])

def Carrier.mult (c : Carrier) (m : Nat) (h : Fin 8) : Nat :=
  Fintype.card {t : Fin (c.selected m).length × Fin (c.selected m).length //
    t.1≠t.2 ∧ label (c.paint m) t.1 t.2=h}/2

def Carrier.infrequent (c : Carrier) (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun h=>0<c.mult m h ∧ c.mult m h≤(c.selected m).length)

def Carrier.certified (c : Carrier) : Bool :=
  (List.range (2^(c.sites-10))).all (fun mask=>
    decide (10<(c.selected mask).length → 5≤(c.infrequent mask).card))

theorem transfer (c : Carrier) (m : Nat) (A : Finset Plane) (sites : Fin (c.selected m).length ≃ A)
    (values : Fin 8 → ℝ) (separate : Function.Injective values) (positive : ∀ h, 0≤values h)
    (measure : ∀ i j, i<j → sqDist (sites i).val (sites j).val=values (c.paint m i j)) :
    (c.infrequent m).card≤(rareDistances A).card := by
  classical
  let d := fun h : Fin 8=>Real.sqrt (values h)
  have root (h : Fin 8) : (d h)^2=values h := Real.sq_sqrt (positive h)
  have injective : Function.Injective d := by
    intro x y same
    apply separate
    exact ((root x).symm.trans (congrArg (fun u : ℝ=>u^2) same)).trans (root y)
  have n : A.card=(c.selected m).length := by
    simpa using Fintype.card_congr sites.symm
  let lengths : Fin 8 ↪ ℝ := ⟨d,injective⟩
  have member : (c.infrequent m).map lengths ⊆ rareDistances A := by
    intro t present
    obtain ⟨h,small,rfl⟩ := Finset.mem_map.mp present
    have bounds := (Finset.mem_filter.mp small).2
    have count : pairMultiplicity A (d h)=c.mult m h :=
      Erdos132.PatternMultiplicity.pair_count A sites (c.paint m) values separate measure
        (Real.sqrt_nonneg _) (root h)
    have low : 0<pairMultiplicity A (d h) := count.symm ▸ bounds.1
    have high : pairMultiplicity A (d h)≤A.card := by rw [count,n]; exact bounds.2
    have any : 0<(A.offDiag.filter (fun q=>dist q.1 q.2=d h)).card := by
      change 0<(A.offDiag.filter (fun q=>dist q.1 q.2=d h)).card/2 at low
      omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp any
    obtain ⟨edge,equal⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,edge,equal⟩,low,high⟩
  simpa only [Finset.card_map] using Finset.card_le_card member

end Erdos132.TenResidualExtensions
#print axioms Erdos132.TenResidualExtensions.transfer
