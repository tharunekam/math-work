"""Exact rank-14 suffix bound without a suffix dictionary or a case split."""
from pathlib import Path
import hashlib, json, lzma, subprocess, sys
from bounds import check_rup

def formula():
    # Variables 1..68 stand for physical sites 22..89, respectively.
    clauses=[tuple(-(a+1+k*d) for k in range(4))
             for d in range(1,23) for a in range(68-3*d)]
    last=68
    def neg(x):
        return not x if type(x) is bool else -x
    def emit(*xs):
        if not any(x is True for x in xs):
            clauses.append(tuple(x for x in xs if x is not False))
    def at_least(xs,need):
        nonlocal last
        prev={0:True}
        for i,x in enumerate(xs,1):
            nxt={0:True}
            for k in range(1,min(i,need)+1):
                a,b=prev.get(k,False),prev[k-1]
                last+=1; t=nxt[k]=last
                emit(-t,a,x); emit(-t,a,b)
                emit(neg(a),t); emit(-x,neg(b),t)
            prev=nxt
        emit(prev[need])
    at_least(range(1,24),14)
    at_least(range(24,69),19)
    return last,clauses

def run():
    n,cs=formula()
    dimacs=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode()
    root=Path(__file__).resolve().parent
    rawpath=root/'uniform.lrat'
    if len(sys.argv)>1:
        cnf=root/'uniform.cnf'
        cnf.write_bytes(dimacs)
        run=subprocess.run([sys.argv[1],'--plain','--lrat','--no-binary',str(cnf),str(rawpath)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if run.returncode!=20: raise RuntimeError(run.stdout[-2000:])
        proof=rawpath.read_bytes()
        (root/'uniform.lrat.xz').write_bytes(lzma.compress(proof,preset=1))
    else:
        proof=lzma.decompress((root/'uniform.lrat.xz').read_bytes())
    l,h=check_rup(cs,proof)
    suffix=6003255
    opposite=32645442814336
    board=suffix|(opposite<<23)
    assert suffix.bit_count()==14 and opposite.bit_count()==18 and board < 1<<68
    assert all(not(board&(board>>d)&(board>>(2*d))&(board>>(3*d))) for d in range(1,23))
    out=dict(variables=n,clauses=len(cs),progressions=sum(68-3*d for d in range(1,23)),cnf_sha256=hashlib.sha256(dimacs).hexdigest(),proof_sha256=hashlib.sha256(proof).hexdigest(),original_proof_bytes=len(proof),derived=l,references=h,sharp_witness={'suffix':suffix,'opposite':opposite})
    if len(sys.argv)>1:(root/'uniform-result.json').write_text(json.dumps(out,indent=2)+'\n')
    else: assert out==json.loads((root/'uniform-result.json').read_bytes())
    print(json.dumps(out),flush=True)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    run()
