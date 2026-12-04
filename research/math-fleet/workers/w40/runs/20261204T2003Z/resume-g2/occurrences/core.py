"""Construct and kernel-check a static-occurrence replay for an archived split core."""
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,time

HERE=Path(__file__).resolve().parent


def pages(name, typ, values):
    names=[]; rows=[]
    for i in range(0,len(values),32):
        var=f'{name}p{i//32}';names.append(var)
        rows.append(f'private def {var} : Array ({typ}) := #['+','.join(values[i:i+32])+']')
    rows.append(f'private def {name}pages : Array (Array ({typ})) := #['+','.join(names)+']')
    rows.append(f'private def {name} (i : Nat) : Option ({typ}) := do\n  let p ← {name}pages[i/32]?\n  p[i%32]?')
    return '\n'.join(rows)+'\n'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--cnf',required=True,type=Path)
    p.add_argument('--tree',required=True,type=Path)
    p.add_argument('--work',required=True,type=Path)
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    rows=[];units=[];hits={}
    for s in a.cnf.read_text().splitlines():
        if not s or s[0] in 'pc':continue
        xs=list(map(int,s.split())); assert xs.pop()==0
        bits={2*(abs(v)-1)+(v>0) for v in xs}
        if len(bits)<=1:units.append(len(rows))
        else:
            for bit in bits:hits.setdefault(bit,[]).append(len(rows))
        rows.append(sum(1<<k for k in bits))
    ts=list(map(int,a.tree.read_text().split()))
    levels=[0];depth=0
    for v in ts:
        d=levels.pop();depth=max(depth,d)
        if v:levels.extend((d+1,d+1))
    assert not levels
    paths=[HERE.parent/'dpll/MaskPropagation.lean',HERE.parent/'packing/SignedDPLL.lean',HERE/'Occurrences.lean']
    src='import Init\n'+'\n'.join('\n'.join(x for x in path.read_text().splitlines() if not x.startswith('import ')) for path in paths)
    src+='\nnamespace W40OccurrenceCore\n'+pages('db','Nat',list(map(hex,rows)))
    litlist=lambda xs:'['+','.join(map(str,xs))+']'
    src+=pages('buckets','List Nat',[litlist(hits.get(i,[])) for i in range(max(hits)+1)])
    src+='def hits (i : Nat) : List Nat := (buckets i).getD []\n'
    src+='def next (_ : Nat) : List Nat → Option (Nat × List Nat)\n  | [] => none\n  | x::xs => some (x,xs)\n'
    src+='private def tokens := ('+litlist([2*abs(x)+(x<0) for x in ts])+' : List Nat)\n'
    src+=f'theorem core_unsat : ¬ ∃ v, W40Occurrences.DbSat v db :=\n  W40Occurrences.run_sound db {litlist(units)} hits 1042 {depth+1} next tokens (by decide +kernel)\nend W40OccurrenceCore\n#print axioms W40OccurrenceCore.core_unsat\n'
    output=a.work/'OccurrenceCore.lean';output.write_text(src)
    start=time.monotonic();cmd=[str(a.lean),'-j1','-s','131072',str(output)]
    r=subprocess.run(cmd,text=True,capture_output=True)
    out={'lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),
         'core_sha256':sha256(a.cnf.read_bytes()).hexdigest(),'tree_sha256':sha256(a.tree.read_bytes()).hexdigest(),
         'code_sha256':sha256(HERE.joinpath('Occurrences.lean').read_bytes()).hexdigest(),
         'source_sha256':sha256(src.encode()).hexdigest(),'bytes':len(src.encode()),'decisions':len(ts)//2,'clauses':len(rows),
         'command':cmd,'exit_code':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'elapsed_seconds':round(time.monotonic()-start,3)}
    (HERE/f'{a.cnf.stem}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2),flush=True);raise SystemExit(r.returncode)


if __name__=='__main__':main()
