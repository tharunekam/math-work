"""Verify the entire anchor-257 numerical packet with the pinned W43 scalar model.

Run from a math-work checkout. Requires Python standard library and Git.
"""
import base64,hashlib,json,subprocess,sys,tempfile,zlib
from pathlib import Path
B=Path(__file__).resolve().parent
REV='95984cf19e2e7654163d313ff5c97a2a0fbfc29e'
SRC='research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7/generator/'
def main():
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for f in ['sharp_model_base.py','durable_sharp_v9_residue.py','SevenArith.snapshot.lean']:
            (t/f).write_bytes(subprocess.check_output(['git','show',REV+':'+SRC+f]))
        sys.path.insert(0,str(t))
        from durable_sharp_v9_residue import Model
        report=json.loads((B/'result/full-replay.json').read_text())
        assert hashlib.sha256((t/'durable_sharp_v9_residue.py').read_bytes()).hexdigest()==report['scalar_sha256']
        m=Model('fermat257',(t/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,False,True,mersenne_odd_tail=True)
        raw=zlib.decompress(base64.b64decode((B/'result/cutoffs.zlib.b64').read_bytes()))
        assert hashlib.sha256(raw).hexdigest()==report['cutoff_sha256']
        it=iter(raw);nodes=leaves=depth=0
        def check(x,n,level):
            nonlocal nodes,leaves,depth
            mant=next(it);u=n+(mant << (next(it) if mant>=128 else 0));v=16*u
            params=m.params(x);s,z,o,_=params
            assert 5<=u and n<=u and m.sharp(x,params,u,v)
            cs=[p for p in m.range_candidates(x,o,s,n,u) if not m.skip(p,x,s,z)]
            nodes+=1;leaves+=not cs;depth=max(depth,level)
            return [u,v,[[p,check([p]+x,p+1,level+1)] for p in cs]]
        cert=check([11,43,257,23,137,547],3,1)
        assert next(it,None) is None and (nodes,leaves,depth)==(report['nodes'],report['leaves'],report['max_depth'])
        digest=hashlib.sha256(json.dumps(cert,separators=(',',':')).encode()).hexdigest()
        assert digest==report['raw_tree_sha256']
        print(json.dumps(dict(nodes=nodes,leaves=leaves,max_depth=depth,root_sha256=digest,external_replay='pass',lean_kernel=False),indent=2))
if __name__=='__main__':main()
