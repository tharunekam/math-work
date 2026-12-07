"""Emit compact Lean declarations for the two independently replayed LRAT sweeps."""
from pathlib import Path
import json, sys
from math import ceil

def lookup(rows,start=0):
    if len(rows)==1:
        return rows[0]
    mid=len(rows)//2
    return f"(if i < {start+mid} then {lookup(rows[:mid],start)} else {lookup(rows[mid:],start+mid)})"

def list_of(xs):
    return '['+','.join(map(str,xs))+']'

def generate(core, out, name):
    inputs=core['rules']
    steps=core['steps']
    base=len(inputs)
    last=base+len(steps)-1
    triangle='true' if core['triangle'] else 'false'
    rules=[]
    for rule in inputs:
        if rule[0]=='ring':
            rules.append('(.ring '+list_of(rule[1:])+')')
        else:
            rules.append('(.'+rule[0]+' '+' '.join(map(str,rule[1:]))+')')
    def declaration(label, rows, low, type):
        # Each row is a constant. Splitting dictionary pages bounds the size of
        # an individual checked term and gives kernel reduction logarithmic depth.
        out=[]
        width=32
        pages=[]
        for offset in range(0,len(rows),width):
            stem=label+str(offset//width)
            subset=rows[offset:offset+width]
            indices=list(range(low+offset,low+offset+len(subset)))
            # The lookup for a one-row page does not require its argument.
            param='i' if len(subset)>1 else '_i'
            out.append(f'private def {stem} ({param} : Nat) : {type} :=\n  '+lookup(subset,indices[0])+'\n')
            pages.append((indices[0],stem+' i'))
        def table(rows):
            if len(rows)==1: return rows[0][1]
            k=len(rows)//2
            return f'(if i < {rows[k][0]} then {table(rows[:k])} else {table(rows[k:])})'
        out.append(f'def {label} (i : Nat) : {type} :=\n  '+table(pages)+'\n')
        return '\n'.join(out)
    def codes(lits):
        return [2*abs(lit)+(1 if lit<0 else 0) for lit in lits]
    ns='W402.Ball'+name
    data='import BallModel\n\nnamespace '+ns+'\nopen W402.UnitResolution W402.BallModel\n\n'
    data+=declaration('inputRule',rules,0,'Rule')+'\n'
    data+=declaration('derivedCodes',[list_of(codes(s['clause'])) for s in steps],base,'List Nat')+'\n'
    data+=declaration('parents',[list_of(h-1 for h in s['hints']) for s in steps],base,'List Nat')+'\n'
    data+=f"""def literal (code : Nat) : Literal := ⟨code / 2, decide (code % 2 = 0)⟩

def clauses (i : Nat) : Clause :=
  if i < {base} then (inputRule i).clause else (derivedCodes i).map literal

def audit (i : Nat) : Bool :=
  if i < {base} then (inputRule i).valid {triangle} else validStep clauses parents i

def band (start count : Nat) : Bool :=
  (List.range count).all (fun k => audit (start+k))

theorem band_sound {{start count : Nat}} (ok : band start count = true) (i : Nat)
    (lo : start ≤ i) (hi : i < start + count) : audit i = true := by
  have yes := List.all_eq_true.mp ok (i-start) (List.mem_range.mpr (by omega))
  simpa only [show start + (i-start) = i by omega] using yes

end {ns}
"""
    (out/(name+'BallData.lean')).write_text(data)
    chunks=[]
    width=32
    for start in range(0,last+1,width):
        count=min(width,last+1-start)
        mod=name+'Ball'+f'{start//width:02}'
        thm='verified'+str(start)
        src=f"""import {name}BallData

namespace {ns}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem {thm} : band {start} {count} = true := by decide +kernel

end {ns}
"""
        (out/(mod+'.lean')).write_text(src)
        chunks.append((start,count,mod,thm))
    s=''.join('import '+mod+'\n' for _,_,mod,_ in chunks)
    s+='\nnamespace '+ns+'\nopen W402.UnitResolution W402.BallModel\n\n'
    s+=f'private theorem verified (i : Nat) (within : i ≤ {last}) : audit i = true := by\n'
    for start,count,mod,thm in chunks[:-1]:
        end=start+count
        s+=f'  by_cases below : i < {end}\n  · exact band_sound {thm} i (by omega) below\n'
        # Repeated hypotheses must survive the next declaration without shadowing.
        s+=f'  have after{end} : {end} ≤ i := by omega\n  clear below\n'
    start,count,mod,thm=chunks[-1]
    s+=f'  exact band_sound {thm} i (by omega) (by omega)\n\n'
    s+=f"""theorem no_model (value : Nat → Bool) (model : LocalModel {triangle} value) : False := by
  apply database_sound value clauses parents {base} {last}
  · intro i early
    have ok := verified i (by omega)
    rw [audit, if_pos early] at ok
    rw [clauses, if_pos early]
    exact rule_sound model (inputRule i) ok
  · intro i late final
    have ok := verified i final
    simpa only [audit, if_neg (Nat.not_lt.mpr late)] using ok
  · rfl

end {ns}
#print axioms {ns}.no_model
"""
    (out/(name+'Ball.lean')).write_text(s)
    return [name+'BallData']+[x[2] for x in chunks]+[name+'Ball']

if __name__=='__main__':
    directory=Path(sys.argv[1])
    out=Path(sys.argv[2])
    out.mkdir(exist_ok=True,parents=True)
    modules=['UnitResolution','BallModel']
    for tag,name in [('open','Open'),('triangle','Triangle')]:
        core=json.loads((directory/(tag+'-core.json')).read_bytes())
        modules+=generate(core,out,name)
    (out/'order.json').write_text(json.dumps(modules,indent=2)+'\n')
