"""Replay the order-twelve marked thresholds and the order-fifteen marginal contradiction."""
import collections
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parent
def native(a,**kw):return subprocess.run(list(map(str,a)),capture_output=True,check=True,**kw)
def main():
    report={}
    with tempfile.TemporaryDirectory()as td:
        b=Path(td)
        native(['cc','-O3','-mpopcnt',ROOT/'joint-filter.c','-o',b/'filter'])
        native(['c++','-O3','-std=c++20',ROOT/'enumerate_by_rows.cpp','-o',b/'rows'])
        expected={133:257959,134:4881,135:89,136:4}
        for e,h in [(133,9),(134,10),(135,11),(136,12)]:
            # The largest input has 257,959 words. Stream each stratum so the
            # exact checker can run under a small memory limit.
            qa=b/'qualified';qe=b/'qualification-log'
            with qa.open('wb')as outf,qe.open('wb')as err:
                proc=subprocess.Popen([str(b/'filter'),'12','36',str(h)],stdin=subprocess.PIPE,stdout=outf,stderr=err)
                count=0
                with gzip.open(ROOT/'ordinary12.gz','rb')as inp:
                    for word in inp:
                        if word.count(b'1')==e:proc.stdin.write(word);count+=1
                proc.stdin.close();assert proc.wait()==0 and count==expected[e]
            old=qa.read_bytes().splitlines()
            dest=b/'masks';z=native([b/'rows',12,220-e-h,dest],input=qa.read_bytes())
            seen=collections.Counter();hh=collections.Counter()
            for l in dest.read_bytes().splitlines():
                i,*r=map(int,l.split());word=old[i];assert len(r)==12
                assert all(0<=v<4096 and not(v>>j&1)for j,v in enumerate(r))
                assert all(not(r[x]>>y&1 and r[y]>>x&1)for x,y in itertools.combinations(range(12),2))
                hole=[]
                for k,(x,y,z)in enumerate(itertools.combinations(range(12),3)):
                    fork=any(r[a]>>u&1 and r[a]>>v&1 for a,u,v in [(x,y,z),(y,x,z),(z,x,y)])
                    if word[k]==49:assert not fork
                    elif not fork:hole.append((x,y,z))
                size=len(set(itertools.chain.from_iterable(hole)));assert size>=10 and len(hole)<=h
                seen[size]+=1;hh[len(hole)]+=1
            report[e]=dict(filter=qe.read_text().strip(),holes=dict(hh),supports=dict(seen),
                           orientation_sha256=hashlib.sha256(dest.read_bytes()).hexdigest())
        report['projection']=json.loads(native(['node',ROOT/'project.cjs']).stdout)
        patterns=[]
        for mixed in range(21):
            for lowholes in range(21):
                highholes=20-mixed-lowholes
                if highholes>=0 and 3*lowholes+mixed==18 and 3*highholes+2*mixed==42 and 2*mixed<=6:
                    patterns.append([lowholes,mixed,highholes])
        assert patterns==[[6,0,14],[5,3,12]]
        report['hole_counts']=patterns
        report['matching_contradictions']=[]
        for m in range(4):
            upper=36*(2 if m else 1)+8*(6-2*m)
            lower=96+2*m+3*(5-m)
            assert lower>upper
            report['matching_contradictions'].append([m,lower,upper])
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
