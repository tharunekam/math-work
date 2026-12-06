"""Bind solver input order and the sorted contiguous catalogue by a kernel-checked permutation."""
from hashlib import sha256
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent

def generate(out):
    original=[int(s.split()[0]) for s in (HERE.parent/'search/odd-maxima23.tsv').read_text().splitlines()]
    ordered=sorted(original)
    assert len(set(original))==len(original)==2892 and original!=ordered
    assert sha256(('\n'.join(map(str,ordered))+'\n').encode()).hexdigest()=='78f1cfb7953301e3667618667eb33e0af6221daaa8cdcd004743e09820026bfe'
    text=['import ContiguousReduction','import Lean.Elab.Tactic.Cbv','','namespace Erdos142Interval90.CatalogueOrder',
          'open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.ContiguousReduction',
          'set_option maxRecDepth 65536','set_option maxHeartbeats 0','set_option cbv.warning false',
          f'def original : List Nat := {original}',f'def sorted : List Nat := {ordered}',
          'theorem same : original.mergeSort = sorted := by decide_cbv',
          'theorem listed {m : Nat} (h : m ∈ original) : m ∈ sorted := by',
          '  rw [←same]','  simpa only [List.mem_mergeSort] using h',
          'theorem size_and_mask : sorted.all goodWord = true := by decide +kernel',
          '#print axioms listed','#print axioms size_and_mask','end Erdos142Interval90.CatalogueOrder','']
    (out/'CatalogueOrder.lean').write_text('\n'.join(text))
if __name__=='__main__':generate(Path(sys.argv[1]))
