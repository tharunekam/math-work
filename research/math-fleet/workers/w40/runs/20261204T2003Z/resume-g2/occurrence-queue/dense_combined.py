"""Assemble the complete 911-direct and 988 one-pass indexed residual candidate."""
from pathlib import Path
import sys,re
from symmetric_masks import convert
HERE=Path(__file__).resolve().parent
D=HERE.parent/'dense-refuter'
def code(p):
 return '\n'.join(x for x in p.read_text().splitlines() if not x.startswith(('import ','#print ')))+'\n'
def main():
 src,fast,assum,dest=map(Path,sys.argv[1:5]);mode=sys.argv[5] if len(sys.argv)>5 else 'official'
 s=src.read_text()
 a=s.index('namespace W40BranchProgram');b=s.index('namespace W40NumericSearch',a)
 term='namespace W40ProgramSearch\nopen W40PairCheck\ninductive Plan where\n  | leaf\n  | split (pivot : Lit) (yes no : Plan)\nend W40ProgramSearch\n'
 s=s[:a]+term+s[b:];a=s.index('def bit (v s : Nat)');b=s.index('end W40NumericSearch',a);s=s[:a]+s[b:]
 s=s.replace('open W40Atoms W40Rules W40Coloring W40Reflection W40PairCheck W40PairMask W40BranchProgram W40ProgramSearch','open W40Atoms W40Rules W40Coloring')
 needle=s.index('def rawSearch (i : Nat)');p=s.index('namespace W40FullPairs',s.index('end W40Filter'));op=s[p:s.index('private def gaps',p)]
 hdr=code(D/'MaskSolver.lean');hdr=hdr[:hdr.index('def step ')]+hdr[hdr.index('inductive Plan where'):hdr.index('def solve ')]+'end W40MaskSolver\n'
 geo=code(D/'GuardedRows.lean');geo=geo[:geo.index('def checked (p q : Cube)')]+'end W40GuardedRows\n'
 ranked=code(D/'RankedRows.lean');ranked=ranked[:ranked.index('def checkedRows')]+'end W40GuardedRows\n'
 link=code(HERE/'Geometry.lean').replace('W40DenseTree','W40FastDenseTree').replace('readRow','rankedRow').replace('row_valid pk','ranked_models pk')
 s=s[:needle]+'end W40FullPairs\n'+hdr+code(fast)+geo+code(D/'DenseInverse.lean')+ranked+link+op+s[needle:]
 s=s.replace('W40NumericSearch.accepts','W40FastDenseTreeGeometry.checked').replace('W40NumericSearch.target','W40FastDenseTreeGeometry.target')
 s=convert(s)
 # All 150 terminal nodes share this same shape.
 s=s.replace('set_option maxRecDepth 16384 in\ndef tree : Plan :=','private def tip : Plan := .leaf false\nset_option maxRecDepth 16384 in\ndef tree : Plan :=').replace('(.leaf false)','tip')
 if mode=='common':s='import Init\n'+s.split('\n',1)[1][:s.split('\n',1)[1].index('namespace W40FullCover')]
 dest.write_text(s);print(len(s.encode()))
if __name__=='__main__':main()
