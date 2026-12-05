"""Generate a certified direct-chain bypass for 911 real pairs, leaving 988 expensive residual pairs."""
from pathlib import Path
import re,sys
from assemble import pack,NS
HERE=Path(__file__).resolve().parent
def build(units,entry):
    rows=[ln.split() for ln in units.read_text().splitlines()];cache={};counts=[]
    for row in rows:
        if row[2]!='closed':counts.append(0);continue
        seq=tuple(map(int,row[3:]));counts.append(cache.setdefault(seq,len(cache)+1))
    assert len(counts)==1899 and sum(x!=0 for x in counts)==911 and len(cache)==366
    ns='namespace W40Shortcut\n'
    a=ns+'def positions : Array Nat := #['+','.join(hex(sum(v<<(9*j) for j,v in enumerate(counts[i:i+32]))) for i in range(0,len(counts),32))+']\n'
    a+='def proofWords : Array Nat := #['+','.join(hex(x) for x in [1]+[pack(xs,16) for xs in cache])+']\nend W40Shortcut\n'
    s=entry.read_text()
    s=s[s.index('theorem pair_target '):s.index('end W40FullPairs',s.index('theorem pair_target '))]
    s=s.replace('theorem pair_target {i : Nat} (low : i < 1899) (passes : Passed)','theorem fromSingle {i : Nat} (low : i < 1899) (ok : W40FullPairs.single i = true)').replace('  have ok := checked low passes\n','')
    return a+(HERE/'Shortcut.lean.in').read_text().replace('@@FROM_SINGLE@@',s)
def check_direct():
    name='W40Shortcut';s='namespace '+name+'\n'
    for i in range(80):
        s+=f'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 8000000 in\ntheorem quick{i} : batch direct {i} = true := by decide +kernel\n'
    s+='private theorem proveCons {p : Nat → Bool} {x : Nat} {xs : List Nat} (h : p x = true) (t : xs.all p = true) : (x::xs).all p = true := by simp only [List.all_cons,h,t,Bool.and_self]\n'
    s+='set_option maxRecDepth 16384 in\ntheorem quick : All direct := by\n  intro j hj\n  have yes : (List.range 80).all (batch direct) = true :=\n    '+''.join(f'(proveCons quick{i} ' for i in range(80))+'rfl'+')'*80+'\n  exact List.all_eq_true.mp yes j (List.mem_range.mpr hj)\nend W40Shortcut\n'
    return s
def root(cover):
    s=cover[cover.index('theorem matched_target'):cover.index('def rowCovered')]
    s=s.replace('theorem matched_target','theorem matchedHard').replace('(passes : Passed)','(hard : All residual)').replace('pair_target valid passes', 'answer valid quick hard')
    t=cover[cover.index('theorem cover (passes : Passed)'):cover.index('end W40FullCover',cover.index('theorem cover (passes : Passed)'))]
    t=t.replace('theorem cover (passes : Passed)','theorem hardCover (hard : All residual)').replace('matched_target good passes','matchedHard good hard')
    ns='namespace W40Shortcut\nopen W40Coloring W40Rules W40Reflection W40PairData W40FullPairs W40FullCover\n'
    return ns+s+t+f'theorem exactTarget (p : All residual) : {NS}.H1 := hardCover p\nend W40Shortcut\n#print axioms W40Shortcut.exactTarget\n'
if __name__=='__main__':
    units,entry,cover,wd=map(Path,sys.argv[1:])
    (wd/'Shortcut.lean').write_text('import Entries\n'+build(units,entry))
    (wd/'Direct911.lean').write_text('import Shortcut\n'+check_direct()+'#print axioms W40Shortcut.quick\n')
    (wd/'Root988.lean').write_text('import Direct911\nimport ExactOuter\n'+root(cover.read_text()))
