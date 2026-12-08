"""Generate a pure computational certificate and its exact transfer to the existing rational grid."""
from pathlib import Path
import sys,re,json

p=Path(__file__).resolve().parent
original=Path(sys.argv[1]).resolve()
old='A154258.SevenGrid'
new='A154258.PureGrid'
source=(original/'SevenGrid.lean').read_text()
source=re.sub(r'^import [^\n]+\n','',source,flags=re.M).replace(old,new).replace('ℕ','Nat').replace('ℤ','Int')
fib=[0,1]
for _ in range(300):fib.append(fib[-1]+fib[-2])
def coeff(i):
    if i==0:return 0,0
    if i==39:return 1,0
    if i>39:return fib[i-40],fib[i-39]
    k=39-i;sign=1 if k%2==0 else -1
    return sign*fib[k+1],-sign*fib[k]
data=',\n  '.join('('+str(a)+','+str(b)+')' for a,b in map(coeff,range(300)))
table='private def coefficients : Array (Int × Int) := #[\n  '+data+'\n]\n\ndef coeff (i : Nat) : Int × Int := coefficients[i]?.getD (0,0)\n\n'
source=source[:source.index('def coeff (i : Nat)')]+table+source[source.index('def denom : Int'):]
(p/'PureSevenGrid.lean').write_text('import Init\n'+source)
def split_cases(var,count):
    return '  obtain '+ ' | '.join(['rfl']*count)+' : '+' ∨ '.join(f'{var}={i}' for i in range(count))+' := by omega'
for ph in range(2):
    ns=f'{new}.P{ph}'
    rows=[l for l in (original/f'SevenGridP{ph}Data.lean').read_text().splitlines() if l.startswith('private noncomputable def branch')]
    assert len(rows)==511
    for start in range(0,len(rows),16):
        page=start//16; parent='PureSevenGrid' if page==0 else f'PureP{ph}Page{page-1:02}'
        declarations=[l.removeprefix('private ') for l in rows[start:start+16]]
        body='\n'.join(declarations)
        (p/f'PureP{ph}Page{page:02}.lean').write_text(f'import {parent}\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace {ns}\n'+body+f'\nend {ns}\n')
    (p/f'PureP{ph}Data.lean').write_text(f'import PureP{ph}Page31\nnamespace {ns}\nnoncomputable def tree : SearchTree := branch510\nend {ns}\n')
    for b in range(30):
        h=[f'import PureP{ph}Data','set_option maxHeartbeats 0','set_option maxRecDepth 200000','set_option Elab.async false',f'namespace {ns}']
        for u in range(10):
            i=10*b+u
            h.append(f'private theorem checkedRow{i} : ∀ j : Fin 300, labelOK tree {ph} {i} j.val = true := by decide +kernel')
        h.extend([f'theorem block{b:02} (u : Fin 10) (j : Fin 300) : labelOK tree {ph} ({10*b}+u.val) j.val = true := by','  obtain ⟨k,hk⟩ := u',split_cases('k',10)])
        h.extend(f'  · exact checkedRow{10*b+u} j' for u in range(10));h+= [f'#print axioms block{b:02}',f'end {ns}','']
        (p/f'PureP{ph}B{b:02}.lean').write_text('\n'.join(h))
    last=(original/f'SevenGridP{ph}Complete.lean').read_text().replace(f'import SevenGridP{ph}',f'import PureP{ph}').replace(old,new).replace('ℕ','Nat')
    last=last.replace('  fin_cases k','  obtain ⟨kk,hk⟩ := k\n'+split_cases('kk',30))
    (p/f'PureP{ph}Complete.lean').write_text(last)
bridge="""import SevenGrid
import PureSevenGrid
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SevenGrid
private theorem coeff_matches : ∀ i : Fin 300, coeff i.val = A154258.PureGrid.coeff i.val := by decide +kernel
theorem pure_grid_eq (i j : Fin 300) : grid i.val j.val = A154258.PureGrid.grid i.val j.val := by
  simp only [grid, A154258.PureGrid.grid, coeff_matches i, coeff_matches j, denom,
    A154258.PureGrid.denom, phiNumerator, A154258.PureGrid.phiNumerator]
theorem pure_point {ph x : Nat} (h : GridPoint ph x) : A154258.PureGrid.GridPoint ph x := by
  obtain ⟨i,j,a,eq⟩ := h
  exact ⟨i,j,a,(pure_grid_eq i j).symm.trans eq⟩
#print axioms pure_grid_eq
#print axioms pure_point
end A154258.SevenGrid
"""
(p/'PureGridTransfer.lean').write_text(bridge)
for ph in range(2):
    original_complete=(original/f'SevenGridP{ph}Complete.lean').read_text()
    stmt=original_complete[original_complete.index('theorem phase_excluded'):].split(' :=',1)[0]
    adapter=f'import PureGridTransfer\nimport PureP{ph}Complete\nnamespace {old}.P{ph}\n'+stmt+f' :=\n  {new}.P{ph}.phase_excluded (pure_point ay) (pure_point az) (pure_point au)\n    (pure_point av) (pure_point aw) lo hi a b c\n#print axioms phase_excluded\nend {old}.P{ph}\n'
    (p/f'SevenGridP{ph}Complete.lean').write_text(adapter)
