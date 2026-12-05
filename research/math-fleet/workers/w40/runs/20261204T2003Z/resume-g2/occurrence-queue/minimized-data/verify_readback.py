"""Check every Lean-exported ordered direct chain, unordered minimized core, coordinate and tree."""
from pathlib import Path
import sys,hashlib,struct,json
bin_path,mini,tree,unit,known,out=map(Path,sys.argv[1:7]);exempt=988-int(sys.argv[7]);blob=bin_path.read_bytes();words=struct.unpack('<'+'H'*(len(blob)//2),blob);pos=0
rows=mini.read_text().splitlines();ts=tree.read_text().splitlines();ds=unit.read_text().splitlines();ks={o['i'] for o in json.loads(known.read_bytes())} if exempt else set();totals=[0]*4
for i in range(1899):
 m=list(map(int,rows[i].split()));t=ts[i].split();dr=ds[i].split();left,right,sz=words[pos:pos+3];pos+=3;assert left==int(t[0][1:]) and right==int(t[1][1:]),(i,'key');actual=words[pos:pos+sz];pos+=sz
 if dr[2]=='closed':assert list(actual)==list(map(int,dr[3:])),(i,'direct');totals[0]+=sz
 elif i in ks:assert not actual,(i,'exempt')
 else:assert sorted(actual)==sorted(m),(i,'core',len(actual),len(m),sorted(set(actual)^set(m))[:10]);totals[1]+=sz
 expected=[0 if not v else 2*abs(v)+(v<0) for v in map(int,t[4:])];assert words[pos:pos+len(expected)]==tuple(expected),(i,'tree');pos+=len(expected);totals[2]+=expected.count(0);totals[3]+=len(expected)-expected.count(0)
assert 2*pos==len(blob)
result=dict(cells=1899,residuals=988-exempt,exempt=exempt,direct_count=911,direct_reasons=totals[0],core_memberships=totals[1],tree_leaves=totals[2],tree_branches=totals[3],readback_bytes=len(blob),sha256=hashlib.sha256(blob).hexdigest(),all_correct=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(result)
