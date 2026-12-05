module
public import CoverageCore
public section

namespace Erdos132.Coverage.NineSpectra
open Erdos132.Coverage

@[expose] def edge (n code a b : Nat) : Nat := (code / 4^(edgePos n (min a b) (max a b))) % 4

@[expose] def spectrum (n code : Nat) : List Nat := (List.range 4).map fun c =>
  ((List.range n).flatMap fun a => (List.range n).filter fun b => a < b && edge n code a b == c).length

@[expose] def degree (n code v c : Nat) : Nat :=
  ((List.range n).filter fun u => u != v && edge n code u v == c).length

@[expose] def model5521 : Nat := 3147022743509375416464
@[expose] def model5522 : Nat := 696431585994286357392
@[expose] def model5523 : Nat := 2268414264231282321924
@[expose] def model5524 : Nat := 4718767191127854824292

theorem model_spectra :
    spectrum 9 model5521 = [6, 9, 15, 6] ∧
    spectrum 9 model5522 = [9, 9, 9, 9] ∧
    spectrum 9 model5523 = [6, 6, 18, 6] ∧
    spectrum 9 model5524 = [9, 4, 7, 16] := by decide

theorem regular_degrees : ∀ v : Fin 9, ∀ c : Fin 4, degree 9 model5522 v.val c.val = 2 := by decide

#print axioms model_spectra
#print axioms regular_degrees
end Erdos132.Coverage.NineSpectra
