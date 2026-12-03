import CoreBox
import FiniteGridRecords

namespace MO121687.FiniteGrid
open MO121687.TopBox

def CapOK (g U V : ℕ) : Prop :=
  ∀ d, 2 ≤ d → d ≤ 3*g → ∀ u ≤ g, ∀ v ≤ g,
    U < u ∨ V < v → 0 ≤ gap g d u v

def capCheck (g d U V : ℕ) : Bool :=
  (List.range (g+1)).all fun u => (List.range (g+1)).all fun v =>
    if U<u ∨ V<v then decide (0 ≤ cachedGap g d u v) else true

def pointCheck (g d a c h w : ℕ) : Bool :=
  (List.range h).all fun i => (List.range w).all fun j =>
    decide (0 ≤ cachedGap g d (a+i) (c+j))

theorem capCheck_sound {g d U V : ℕ} (h : capCheck g d U V = true) :
    ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v := by
  intro u hu v hv hor
  have hr := List.all_eq_true.mp h u (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp hr v (List.mem_range.mpr (by omega))
  simpa [hor,cachedGap_eq] using hh

theorem pointCheck_sound {g d a c h w : ℕ} (hp : pointCheck g d a c h w = true) :
    ∀ i < h, ∀ j < w, 0 ≤ gap g d (a+i) (c+j) := by
  intro i hi j hj
  have hr := List.all_eq_true.mp hp i (List.mem_range.mpr hi)
  have hx := List.all_eq_true.mp hr j (List.mem_range.mpr hj)
  simpa [cachedGap_eq] using hx

def coreCheck (r : Record) (d : ℕ) : Bool :=
  if r.pointwise then pointCheck r.g d r.a r.c r.h r.w
  else certGap r.g d r.a r.c r.h r.w r.us r.vs

def CoreResult (r : Record) : Prop :=
  CapOK r.g r.capU r.capV ∧ ∀ d, 2 ≤ d → d ≤ 3*r.g → coreCheck r d = true

/-- CoreResult closes a component from the licensed support bounds and two
likelihood-ratio slice tests supplied by finite parameter coverage. -/
theorem cert_of_core_result {n s b : ℕ} {r : Record}
    (hs : s ≤ n) (hb : b ≤ n) (hg0 : 0<r.g) (hg : r.g ≤ n)
    (hh : 0<r.h) (hw : 0<r.w) (ha : r.a+r.h ≤ r.g+1) (hc : r.c+r.w ≤ r.g+1)
    (hal : r.a ≤ r.g-(n-s)) (hcl : r.c ≤ r.g-(n-b))
    (hau : min r.g s < r.a+r.h ∨ r.capU < r.a+r.h)
    (hcu : min r.g b < r.c+r.w ∨ r.capV < r.c+r.w)
    (hslices : r.pointwise = false →
      SliceOK n s r.g r.a r.h r.us ∧ SliceOK n b r.g r.c r.w r.vs)
    (hres : CoreResult r) :
    MO121687.Full.ComponentCertificate (n-r.g) r.g 0 s b := by
  apply qZero_cert_of_hyper hs hb hg0 hg
  intro d hd hdeg
  have hcap := hres.1 d hd hdeg
  have hx := hres.2 d hd hdeg
  cases hpoint : r.pointwise with
  | false =>
    obtain ⟨hu,hv⟩ := hslices hpoint
    apply core_raw_of_check hh hw ha hc hal hcl hau hcu hcap hu hv
    simpa [coreCheck,hpoint] using hx
  | true =>
    apply core_raw_pointwise hh hw ha hc hal hcl hau hcu hcap
    apply pointCheck_sound
    simpa [coreCheck,hpoint] using hx

end MO121687.FiniteGrid
