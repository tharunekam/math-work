"""Extract a reusable canonical clause selection for each full decision tree."""
import argparse
import json
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SAT=HERE.parent.parent/'sat'
TREES=('h1-long.tree','h2-long.tree','h3-long.tree','h4.tree')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*args):
    return subprocess.run(args,text=True,capture_output=True,check=True).stdout


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trees',type=Path,default=HERE.parent/'rotated')
    parser.add_argument('--output',type=Path,default=HERE)
    parser.add_argument('--rounds',type=int,default=8)
    parser.add_argument('--cxx',default='g++')
    parser.add_argument('--jobs',type=int,default=2)
    a=parser.parse_args()
    assert a.rounds>0
    a.output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as temp:
        work=Path(temp)
        verifier=SAT/'verify_dpll.cpp'
        parts=verifier.read_text().split('int main(int argc,char **argv) {')
        assert len(parts)==2
        (work/'replay.hpp').write_text(parts[0])
        run(a.cxx,'-O3','-std=c++17','-I',work,HERE/'conflict_core.cpp','-o',work/'trace')
        run(a.cxx,'-O3','-std=c++17',verifier,'-o',work/'verify')

        def case(n):
            folder=work/f'case{n}'
            folder.mkdir()
            original=SAT/'canonical-cases'/f'h{n}.cnf'
            header,*rows=original.read_text().splitlines()
            _,_,nvars,total=header.split()
            assert len(rows)==int(total)
            tree=a.trees/TREES[n-1]
            active=list(range(len(rows)))
            score={i:0 for i in active}
            record={'case':n,'cnf_sha256':digest(original),'tree_sha256':digest(tree),'rounds':[]}
            core=folder/'selected.cnf'
            def write_core(ids):
                core.write_text(f'p cnf {nvars} {len(ids)}\n'+'\n'.join(rows[i] for i in ids)+'\n')
            for k in range(a.rounds):
                if k:
                    if k%3==1:
                        active.sort(key=lambda i:(score[i],i))
                    elif k%3==2:
                        active.reverse()
                    else:
                        random.Random(n*100+k).shuffle(active)
                write_core(active)
                dest=folder/'ids.txt'
                stat=json.loads(run(work/'trace',core,tree,dest))
                counts=[tuple(map(int,line.split())) for line in dest.read_text().splitlines()]
                score={active[j]:c for j,c in counts}
                selected=sorted(score)
                assert len(selected)==stat['used_clauses'] and stat['input_clauses']==len(active)
                write_core(selected)
                check=json.loads(run(work/'verify',core,tree))
                assert check['independent_replay']=='PASS' and check['branches']==stat['branches']
                record['rounds'].append({'round':k+1,**stat,'canonical_order_verification':check})
                print(f'h{n} round {k+1} clauses {len(selected)}',flush=True)
                active=selected
            record['canonical_order_subset_sha256']=digest(core)
            blocks=[0]*((len(rows)+255)//256)
            for i in active:blocks[i//256] |= 1 << (i%256)
            record['selected_indices_sha256']=sha256((' '.join(map(str,active))+'\n').encode()).hexdigest()
            assert [i for i in range(len(rows)) if (blocks[i//256] >> (i%256))&1]==active
            return record,'def h'+str(n)+' : Array Nat := #['+',\n'.join(hex(b) for b in blocks)+']\n'

        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            outputs=list(pool.map(case,range(1,5)))
    source='namespace W40CoreBitmaps\n\n'+'\n'.join(s for _,s in outputs)+'\nend W40CoreBitmaps\n'
    path=a.output/'CoreBitmaps.lean'
    path.write_text(source)
    receipt={'generator_sha256':digest(HERE/'generate.py'),'tracer_sha256':digest(HERE/'conflict_core.cpp'),
       'verifier_sha256':digest(verifier),'compiler':run(a.cxx,'--version').splitlines()[0],
       'bitmap_lean_sha256':digest(path),'bitmap_lean_bytes':len(source.encode()),
       'scope':'For every case, every selected clause is an unchanged original canonical clause. Every reduction is verified with the unmodified independent DPLL verifier in original canonical order.',
       'cases':[r for r,_ in outputs]}
    (a.output/'receipts.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('Bitmap bytes',len(source.encode()),flush=True)


if __name__=='__main__':
    main()
