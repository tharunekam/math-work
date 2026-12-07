"""Prune positive native-model traces and test each step again on the bare geometry."""
import array,base64,collections,itertools,json,zlib,sys
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(sys.argv[1]);p=base/'host-supply/native-physical'
g=SourceFileLoader('geometry',str(base/'verify-short-companion-pairs.py')).load_module()
flags=g.bare(base.parent/'repo/research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323')
cl=array.array('I');cl.frombytes((base.parent/'classes/classes.u32').read_bytes())
if sys.byteorder!='little':cl.byteswap()
assert g.digest((base.parent/'classes/classes.u32').read_bytes())=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
original=dict(tuple(map(int,l.split())) for l in (base.parent/'classes/bare.txt').read_bytes().splitlines())
fixed=dict(tuple(map(int,l.split())) for l in (base/'known.tsv').read_bytes().splitlines())
def canon(d,t):return min(d,g.ax(d,t),g.ax(d,g.inv[t]))*g.N+t
data=json.loads((p/'all-34.json').read_bytes());proofs=json.loads(zlib.decompress(base64.b64decode(data['trace_zlib_base64'])))
bare={};conditional={}
for m,i,mk,seeds,ss,last,initial in proofs:
    need=set(last[1] if last[0]=='capacity' else [last[1]]);steps=[]
    for step in reversed(ss):
        if step[0]==1:
            _,x,y,z,d,t=step
            if z not in need:continue
            need.remove(z);need.update([x,y]);steps.append(['join',x,y,z,d,t])
        else:
            _,x,y=step
            if y not in need:continue
            need.remove(y);need.add(x);steps.append(['transfer',x,y])
    assert need<=set(seeds);steps.reverse()
    off=mk*g.N
    def witness(signs):
        kk=set()
        for s in steps:
            if s[0]=='join':
                tag,x,y,z,d,t=s; axes=[g.ax(x,y),g.ax(y,z),g.ax(x,z)]
                if not all(signs.get(q)==t for q in axes):kk.add(min(axes)*g.N+t)
        return tuple(sorted(kk))
    row=dict(mark=mk,seeds=sorted(need),steps=steps,terminal=last)
    kc=witness(fixed);assert kc
    if kc not in conditional or len(steps)<len(conditional[kc]['steps']):conditional[kc]=row
    if any(flags[off+x]!=1 for x in need):continue
    if last[0]=='exterior' and flags[off+last[1]]!=2:continue
    if any(cl[off+s[1]]!=cl[off+s[2]] for s in steps if s[0]=='transfer'):continue
    kb=witness(original);assert kb
    if kb not in bare or len(steps)<len(bare[kb]['steps']):bare[kb]=row
for group,cache in [('bare',bare),('conditional',conditional)]:
    families=collections.Counter(len(k) for k in cache);raw=(json.dumps([{'literals':list(k),'witness':v} for k,v in sorted(cache.items())],separators=(',',':'))+'\n').encode()
    r=dict(scope=group,arity=dict(families),genuine_original_rows=len(proofs),records_sha256=g.digest(raw),records_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode())
    (p/f'stripped-{group}.json').write_text(json.dumps(r,separators=(',',':'))+'\n');print(group,families)
