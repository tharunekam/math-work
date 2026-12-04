"""Rebuild a closed watched-replay kernel check on one extracted full split-core CNF."""
import argparse,json,subprocess,time
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def trie(name, type_name, table, depth):
    nodes=[]
    def build(level, items):
        if not items:
            return '.empty'
        if level==0:
            assert len(items)==1
            expr='.value '+items[0][1]
        else:
            l=build(level-1,[(k//2,v) for k,v in items if k%2==0])
            r=build(level-1,[(k//2,v) for k,v in items if k%2==1])
            expr=f'.fork ({l}) ({r})'
        if level%4==0 or level==depth:
            var=f'{name}{len(nodes)}'
            nodes.append(f'private def {var} : W40Watched.Slots ({type_name}) := '+expr)
            return var
        return expr
    top=build(depth,list(table.items()))
    return '\n'.join(nodes)+'\n',top


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--core',required=True,type=Path)
    p.add_argument('--tree',required=True,type=Path)
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--prepared',action='store_true')
    a=p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    masks=[]
    for z in a.core.read_text().splitlines():
        if not z or z.startswith(('p','c')):continue
        row=list(map(int,z.split()));assert row[-1]==0
        masks.append(sum(1 << bit for bit in {2*(abs(v)-1)+(v>0) for v in row[:-1]}))
    tree=list(map(int,a.tree.read_text().split()))
    stack=[0];depth=0
    for v in tree:
        d=stack.pop();depth=max(depth,d)
        if v:stack.extend([d+1]*2)
    assert not stack
    parts=[HERE.parent/'dpll/MaskPropagation.lean',HERE.parent/'packing/SignedDPLL.lean',HERE/'Watched.lean']
    if a.prepared:parts.append(HERE/'Prepared.lean')
    src='import Init\n'+'\n'.join('\n'.join(x for x in f.read_text().splitlines() if not x.startswith(('import ','#print'))) for f in parts)
    src+='\nnamespace WatchedCore\n'
    nums=[]
    for i in range(0,len(masks),16):
        name=f'p{i//16}';nums.append(name)
        src+=f'private def {name} : Array Nat := #['+','.join(map(hex,masks[i:i+16]))+']\n'
    src+='private def pages : Array (Array Nat) := #['+','.join(nums)+']\n'
    src+='def db (i : Nat) : Option Nat := do\n  let page ← pages[i/16]?\n  page[i%16]?\n'
    ts=','.join(str(2*abs(v)+(v<0)) for v in tree)
    src+='def tokens : List Nat := ['+ts+']\ndef next (_ : Nat) : List Nat → Option (Nat × List Nat)\n  | [] => none\n  | h::t => some (h,t)\n'
    if a.prepared:
        pairs,buckets,units={},{},[]
        for i,m in enumerate(masks):
            if m==0 or m.bit_count()==1:
                units.append(i)
            else:
                first=m.bit_length()-1
                second=(m^(1<<first)).bit_length()-1
                pairs[i]=f'({first},{second})'
                for l in (first,second):
                    buckets.setdefault(l,[]).insert(0,i)
        bsource,bname=trie('bucket','List Nat',{k:'['+','.join(map(str,v))+']' for k,v in buckets.items()},12)
        psource,pname=trie('pair','Nat × Nat',pairs,16)
        src+=bsource+psource
        raw_units=','.join(map(str,units))
        check=f'W40Watched.prepared_sound db #[{raw_units}] {bname} {pname} 1042 {depth+1} next tokens'
    else:
        check=f'W40Watched.run_sound db {len(masks)} 1042 {depth+1} next tokens'
    src+=f'theorem core_unsat : ¬ ∃ v, W40Watched.DbSat v db :=\n  {check} (by decide +kernel)\nend WatchedCore\n#print axioms WatchedCore.core_unsat\n'
    path=a.work/'WatchedCore.lean';path.write_text(src)
    start=time.monotonic();r=subprocess.run([a.lean,'-j1',path],text=True,capture_output=True)
    d={'core':a.core.name,'core_sha256':sha256(a.core.read_bytes()).hexdigest(),'tree_sha256':sha256(a.tree.read_bytes()).hexdigest(),
       'source_sha256':sha256(path.read_bytes()).hexdigest(),'source_bytes':len(src.encode()),'input_clauses':len(masks),
       'decisions':len(tree)//2,'fuel':depth+1,'command':'lean -j1 WatchedCore.lean','lean_version':subprocess.check_output([a.lean,'--version'],text=True).strip(),
       'elapsed_seconds':round(time.monotonic()-start,3),'exit_status':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
    print(json.dumps(d,indent=2),flush=True)
    d['prepared_initial_watches']=a.prepared
    (HERE/(a.core.stem+('-prepared' if a.prepared else '')+'-kernel.json')).write_text(json.dumps(d,indent=2)+'\n')
    raise SystemExit(r.returncode)


if __name__=='__main__':
    main()
