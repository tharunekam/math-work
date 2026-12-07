"""Independently regenerate all direct cap vertices and recheck all integer comparisons."""
from pathlib import Path
from math import gcd
from functools import reduce
import base64,hashlib,json,os,subprocess,sys,tempfile
from physical_degree import capacities,graph
here=Path(__file__).resolve().parent
proof=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else here/'direct-133-400.json').read_bytes())
old=json.loads((here/'degree-third.json').read_bytes())['roots']
assert proof['degree'] in ([133,400], [83,250])
keys={m for m,rec in old.items() if rec.get('method')!='ordered-host inverse'}
assert keys==set(proof['roots'])
total=0;vertices=0;rules=0;squares=0;nonempty=0
with tempfile.TemporaryDirectory() as temp:
    tmp=Path(temp)
    checker=tmp/'verify'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-UNDEBUG',here/'verify-direct.cpp','-o',checker],check=True)
    for m in sorted(keys,key=int):
        rec=proof['roots'][m]
        parent=old[m]
        A=graph(int(m))
        ind=parent['cap'] if parent.get('method')=='independence' else None
        W=capacities(int(m),*proof['degree'],independence=ind)
        rows=[(len(W),len(A)),A,*W]
        raw=''.join(' '.join(map(str,row))+'\n'for row in rows).encode()
        assert len(W)==rec['vertices'] and hashlib.sha256(raw).hexdigest()==rec['sha256']
        if not W:continue
        src=tmp/'vertices';src.write_bytes(raw)
        directions=[]
        if rec['squares']:
            indices=base64.b64decode(rec['labels'],validate=True)
            assert len(indices)==len(W)
            for coefficient,index in rec['squares']:
                parent_values=parent['policy']['squares'][index][1]
                directions.append([coefficient]+[parent_values[t] for t in indices])
        rows=[(len(rec['rules']),len(directions))]+[[t]+p for t,p in rec['rules']]+directions
        rule=tmp/'rules';rule.write_text(''.join(' '.join(map(str,row))+'\n'for row in rows))
        result=list(map(int,subprocess.check_output([checker,m,src,rule]).split()))
        assert result==[len(W),len(rec['rules']),len(directions),len(W)*(len(W)+1)//2]
        nonempty+=1;vertices+=len(W);rules+=len(rec['rules']);squares+=len(directions);total+=result[-1]
assert total==proof['paired_inequalities']
print(json.dumps(dict(representatives=len(keys),nonempty=nonempty,vertices=vertices,rules=rules,squares=squares,paired_inequalities=total)))
