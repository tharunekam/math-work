"""Prove the exact remaining cardinality by separately reducing short contiguous intervals."""
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
direct,manifest,out=map(Path,sys.argv[1:]);sel={rec['i'] for rec in json.loads(manifest.read_bytes())}
skip=[s.split()[2]=='closed' for s in direct.read_text().splitlines()]
s='''import Root917
namespace W40CheapBoards
def needsCheck (i : Nat) := !(selected.contains i) && W40Shortcut.index i == 0
private theorem addCount {s a b u v : Nat}
    (h : (List.range' s a).countP needsCheck = u)
    (k : (List.range' (s+a) b).countP needsCheck = v) :
    (List.range' s (a+b)).countP needsCheck = u+v := by
  rw [← List.range'_append_1,List.countP_append,h,k]
'''
terms=[]
for j,i in enumerate(range(0,1899,48)):
 n=min(48,1899-i);v=sum(not skip[k] and k not in sel for k in range(i,i+n))
 s+=f'set_option maxRecDepth 16384 in\ndef cn{j} : PLift ((List.range\' {i} {n}).countP needsCheck = {v}) := ⟨by decide +kernel⟩\n';terms.append((i,n,v,'cn'+str(j)+'.down'))
def balanced(xs):
 if len(xs)==1:return xs[0]
 a=len(xs)//2;ls,ln,lv,l=balanced(xs[:a]);rs,rn,rv,r=balanced(xs[a:]);assert ls+ln==rs;return (ls,ln+rn,lv+rv,f'(addCount (s:={ls}) (a:={ln}) (b:={rn}) (u:={lv}) (v:={rv}) {l} {r})')
s+='set_option maxRecDepth 16384 in\nset_option maxHeartbeats 8000000 in\ntheorem residual_count : (List.range 1899).countP needsCheck = 917 := by\n  rw [List.range_eq_range\']\n  exact '+balanced(terms)[3]+'\n#print axioms residual_count\nend W40CheapBoards\n';out.write_text(s)
