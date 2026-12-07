import H4FinalNative
import Certificate53Spectral
import Decode53

namespace Erdos28.Sparse53.Cert53

open SpectralTable.Certificate53

def tableKey : ℕ → TableIndex
  | 0 => .table0
  | 1 => .table1
  | 2 => .table2
  | 3 => .table3
  | 4 => .table4
  | 5 => .table5
  | 6 => .table6
  | 7 => .table7
  | 8 => .table8
  | 9 => .table9
  | 10 => .table10
  | 11 => .table11
  | 12 => .table12
  | 13 => .table13
  | 14 => .table14
  | 15 => .table15
  | 16 => .table16
  | 17 => .table17
  | 18 => .table18
  | 19 => .table19
  | 20 => .table20
  | 21 => .table21
  | 22 => .table22
  | 23 => .table23
  | _ => .table0

noncomputable def fiveFeature (i a : ℕ) : ℤ :=
  let f := FiveRows.feature a
  match i with
  | 0 => (f.a : ℤ) - 4096
  | 1 => (f.b : ℤ) - 4096
  | 2 => (f.c : ℤ) - 4096
  | 3 => (f.d : ℤ) - 4096
  | 4 => (f.e : ℤ) - 4096
  | _ => 0

noncomputable def tables : Tables :=
  ⟨FiveRows.weight,FiveRows.phase,fiveFeature,fun i => table (tableKey i)⟩

end Erdos28.Sparse53.Cert53
