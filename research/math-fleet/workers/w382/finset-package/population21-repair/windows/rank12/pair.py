from pathlib import Path
import hashlib,json,lzma,subprocess,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'suffix-fourteen'/'lrat'))
from bounds import make_cnf,check_rup
S=749931
F=(1<<11)|(1<<13)
def clean(w):
    return all(not (w&(w>>d)&(w>>(2*d))&(w>>(3*d))) for d in range(1,30))
def source(need):
    n,c=make_cnf(S,need,F)
    dimacs=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in c)).encode()
    return dimacs,c
def check():
    root=Path(__file__).resolve().parent
    pack=root/'pair.lrat.xz'
    result=root/'pair-result.json'
    if len(sys.argv)>1:
        solver=sys.argv[1]
        proved=None
        for need in range(20,0,-1):
            cnf,clauses=source(need)
            inp=root/'pair.cnf';inp.write_bytes(cnf)
            proof=root/'pair.lrat'
            q=subprocess.run([solver,'--plain','--no-binary','--lrat',str(inp),str(proof)],stdout=subprocess.PIPE,check=False)
            if q.returncode==20:
                p=proof.read_bytes()
                check_rup(clauses,p)
                proved=(need,p)
                continue
            if q.returncode!=10:raise ValueError(q.stdout[-500:])
            assert proved and proved[0]==need+1
            lits=[int(l) for line in q.stdout.decode().splitlines() if line.startswith('v ') for l in line[2:].split()]
            witness=sum(1<<(l-1) for l in lits if 1<=l<=45)
            assert witness.bit_count()==need
            pack.write_bytes(lzma.compress(proved[1],preset=1))
            break
        else: raise ValueError('No attainable cardinality')
    else:
        prev=json.loads(result.read_bytes());need,witness=prev['maximum_right'],prev['right_witness']
    cnf,clauses=source(need+1)
    assert clean((S<<22)|F|(witness<<45)) and witness.bit_count()==need
    p=lzma.decompress(pack.read_bytes());l,h=check_rup(clauses,p)
    out={'suffix':S,'required_front':F,'front_sites':[11,13],'maximum_right':need,'right_witness':witness,'cnf_sha256':hashlib.sha256(cnf).hexdigest(),'proof_sha256':hashlib.sha256(p).hexdigest(),'proof_bytes':len(p),'derived':l,'references':h}
    if len(sys.argv)>1:result.write_text(json.dumps(out,indent=2)+'\n')
    else:assert out==prev
    print(json.dumps(out),flush=True)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable Python assertions')
    check()
