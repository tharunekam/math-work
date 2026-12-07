module

prelude
public import CoreFibModRowData
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

theorem row_mem (k s : Nat) (u : RowKind) (hk : 0<k) (row : Row k s)
    (nz : s≠0) (allowed : restriction u s) : s∈rows k u := by
  obtain ⟨hi,par,nm,n2,nm2⟩:=row
  have later (j : Nat) (lo : 0<j) (up : j<k) (h : s∈laterRows k j u) : s∈rows k u := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨j-1,List.mem_range.mpr (by omega),by rwa [show j-1+1=j by omega]⟩
  cases Nat.decLt s (6*k) with
  | isTrue small =>
    cases Nat.decLt s 6 with
    | isTrue h =>
      apply List.mem_append_left
      cases u <;> simp only [restriction] at allowed <;>
        simp only [firstRows,List.mem_cons,List.not_mem_nil,or_false] <;> omega
    | isFalse h =>
      apply later (s/6) (by omega) (by omega)
      cases u <;> simp only [restriction] at allowed <;>
        simp only [laterRows,List.mem_cons,List.not_mem_nil,or_false] <;> omega
  | isFalse large =>
    cases Nat.decLt s (6*k+6) with
    | isTrue h =>
      apply List.mem_append_left
      cases u <;> simp only [firstRows,List.mem_cons,List.not_mem_nil,or_false] <;> omega
    | isFalse h =>
      apply later ((s-6*k)/6) (by omega) (by omega)
      cases u <;> simp only [restriction] at allowed <;>
        simp only [laterRows,List.mem_cons,List.not_mem_nil,or_false] <;> omega

#print axioms row_mem
end A154258.ResidueCertificate.Core.FibModPeriod
