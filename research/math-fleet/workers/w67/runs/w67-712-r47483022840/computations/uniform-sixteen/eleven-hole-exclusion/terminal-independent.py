"""Rerun positive link enumeration into an independent fork-independence check."""
from pathlib import Path
import json,subprocess,sys
R=Path(__file__).resolve().parent
inputs=(R/'high12-h11.txt').read_text().splitlines()
entries=[]
for target in [172,173,174,175,176]:
    parent=R/'source12-expanded.txt' if target==172 else R/'high12-h11.txt'
    gen=subprocess.Popen([str(R/'enumerate-stream'),'12',str(target),str(2**64-1),str(parent),'-','-'],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    js=subprocess.run(['node',str(R/'independent-forks.cjs'),'13','-',str(R/'terminal-positive.txt'),'0'],stdin=gen.stdout,check=True,capture_output=True,text=True)
    gen.stdout.close();err=gen.stderr.read().decode();assert gen.wait()==0
    result=json.loads(js.stdout)
    assert not (R/'terminal-positive.txt').read_bytes() and result['survivors']==0
    import re
    m=re.search(r'n=13 target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1',err)
    assert m and int(m[1])==target and int(m[5])==result['parents']
    entries.append(dict(edge=target,eligible_inputs=int(m[2]),nodes=int(m[3]),links=int(m[5]),independent=result))
print(json.dumps(entries,indent=2))
