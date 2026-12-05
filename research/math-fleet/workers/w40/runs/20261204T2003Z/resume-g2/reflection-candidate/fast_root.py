"""Assemble the fast-mask outer-certificate root or the complete candidate without modifying the pinned original."""
from pathlib import Path
import sys
from assemble import balance

def fast_checks():
    s=['def rowFast (n : Nat) := nodes.all (fast n)',
       'private theorem joinAll {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl']
    for i in range(15):
        for pref,pred in [('g','genuine'),('f','rowFast')]:
            s+=['set_option maxRecDepth 16384 in','set_option maxHeartbeats 4000000 in',
                f'theorem {pref}{i} : nodes{i}.all {pred} = true := by decide +kernel']
    for k,pred in [('g','genuine'),('f','rowFast')]:
        s += [f'theorem {k}All : nodes.all {pred} = true := '+balance([f'{k}{i}' for i in range(15)],'joinAll')]
    s+=['theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by',
        '  apply List.all_eq_true.mpr','  intro n hn','  apply List.all_eq_true.mpr','  intro m hm',
        '  exact fast_sound (List.all_eq_true.mp gAll n hn) (List.all_eq_true.mp gAll m hm)',
        '    (List.all_eq_true.mp (List.all_eq_true.mp fAll n hn) m hm)']
    return '\n'.join(s)+'\n'

def build(source,fast,mode):
    if mode=='modular':
        i=source.index('theorem cover (passes : Passed)')
        return 'import FastCover\nnamespace W40FullCover\nopen W40Reflection W40Coloring W40PairData W40FullPairs\n'+fast_checks()+source[i:]
    i=source.index('def rowCovered');j=source.index('theorem cover (passes : Passed)',i)
    return source[:i]+fast.split('open W40Reflection W40PairData\n')[1].rsplit('end W40FullCover',1)[0]+fast_checks()+source[j:]
if __name__=='__main__':
    s,f,d=map(Path,sys.argv[1:4]);d.write_text(build(s.read_text(),f.read_text(),sys.argv[4]))
