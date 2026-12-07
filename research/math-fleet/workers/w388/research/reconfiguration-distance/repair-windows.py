"""Certify interval families by checking their common intersection, bisecting only positive cases."""
import json,sys,subprocess,hashlib,collections,time,platform
from pathlib import Path
D=Path(__file__).resolve().parent
H=769551; B=10000; k=int(sys.argv[1]); minimum=int(sys.argv[2])
start=1-B;end=H+B;counts=bytearray(end-start+1)
rows=[tuple(map(int,line.split())) for line in (D/'pairs-input.txt').read_text().splitlines()]
assert len(rows)==10070
for q,a in rows:
    i=(a-start)%q;counts[i::q]=bytes([1])*len(counts[i::q])
holes=[j+start for j,h in enumerate(counts) if not h]
groups=collections.defaultdict(list)
for left in range(start,end-H+1):
    h=tuple(z for z in holes if left<=z<=left+H)
    assert h
    if len(h)<=k:groups[h].append(left)
rowsFile=D/'pairs-input.txt';exe=D/'repair-search';out=D/('repair-windows-'+str(k)+'.json')
result=dict(hull=[start,end],target=H+1,k=k,minimum_eligible_prime=minimum,
  source_sha256=hashlib.sha256((D/'repair-search.cpp').read_bytes()).hexdigest(),
  row_table_sha256=hashlib.sha256(rowsFile.read_bytes()).hexdigest(),starts=sum(map(len,groups.values())),
  groups=len(groups),checks=[],success=False)
def try_group(g):
    l,hi=max(g),min(g)+H;tmp=D/'window-candidate.txt'
    argv=list(map(str,[exe,rowsFile,l,hi-l+1,k,minimum,tmp,l]));t=time.monotonic()
    r=subprocess.run(argv,capture_output=True,check=True,text=True)
    result['checks'].append(dict(start_range=[min(g),max(g)],intersection=[l,hi],stdout=r.stdout.strip(),
      elapsed_seconds=round(time.monotonic()-t,3)))
    print(result['checks'][-1],flush=True)
    out.write_text(json.dumps(result,indent=2)+'\n')
    if not r.stdout.startswith('FOUND '):return False
    new=[tuple(map(int,z.split()))for z in tmp.read_text().splitlines()]
    assert [q for q,a in new]==[q for q,a in rows]
    assert sum(a!=b for (_p,a),(_q,b)in zip(rows,new))<=k
    hit=bytearray(len(counts))
    for q,a in new:
        i=(a-start)%q;hit[i::q]=bytes([1])*len(hit[i::q])
    for x in g:
        if hit.find(0,x-start,x-start+H+1)<0:
            left=x;right=x+H
            while left>start and hit[left-start-1]:left-=1
            while right<end and hit[right-start+1]:right+=1
            assert left>start and right<end
            gap=right-left+2;res=[(a-left+1)%q for q,a in new]
            assert all(a and a!=gap%q for (q,_),a in zip(new,res))
            (D/f'gap-{gap}.json').write_text(json.dumps(dict(prime_count=len(new),last_prime=new[-1][0],
                gap=gap,residues=res),separators=(',',':'))+'\n')
            result.update(success=True,interval=[left,right],gap=gap)
            return True
    assert len(g)>1
    mid=len(g)//2
    return try_group(g[:mid]) or try_group(g[mid:])
for g in sorted(groups.values(),key=lambda xs:-len(xs)):
    if try_group(g):break
out.write_text(json.dumps(result,indent=2)+'\n')
