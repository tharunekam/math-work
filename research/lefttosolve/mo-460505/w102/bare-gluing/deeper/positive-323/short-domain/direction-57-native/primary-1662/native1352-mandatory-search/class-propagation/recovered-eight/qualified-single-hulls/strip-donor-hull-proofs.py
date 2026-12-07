"""Remove the choice of native 7#1352 when an archived physical proof uses only bare facts."""
import base64,array,collections,importlib.util,json,itertools,hashlib,sys,zlib
from pathlib import Path
b=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('hulls',b/'replay-single-hulls.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
repo=b.parent/'repo/research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'
raw=bytearray()
for i in [0,1150,2300,3450]:
    j=json.loads((repo/'short-domain'/f'bare-physical-flags-{i}.json').read_bytes());v=zlib.decompress(base64.b64decode(j['flags_zlib_base64']))
    assert g.sha(v)==j['sha256']
    raw.extend(v)
assert g.sha(raw)==j['full_sha256']
overlay=next(repo.rglob('bare-physical-class-4586-overlay.json'))
for p in json.loads(overlay.read_bytes())['new_exterior_indices']:
    assert raw[p]!=1;raw[p]=2
assert g.sha(raw).startswith('6118b3')
rc=(b.parent/'classes/classes.u32').read_bytes();assert g.sha(rc)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
cc=array.array('I');cc.frombytes(rc)
if sys.byteorder!='little':cc.byteswap()
bare=dict(tuple(map(int,l.split())) for l in (b.parent/'classes/bare.txt').read_bytes().splitlines())
assert len(bare)==109
fixed=dict(tuple(map(int,l.split())) for l in (b/'known.tsv').read_bytes().splitlines())
recs={}
marks=collections.Counter()
for path in sorted((b/'single-hulls').glob('marks-*.json')):
    data,rows=g.unpack(path)
    for row in rows:
        p=g.N*row['mark'];key=row['key'];t,arms=g.family(key)
        if any(raw[p+x]!=1 for x in row['seeds']):continue
        code,last=row['terminal']
        if code=='exterior' and raw[p+last]!=2:continue
        if any(cc[p+x[1]]!=cc[p+x[2]] for x in row['steps'] if x[0]=='transfer'):continue
        needed={key}
        for tag,x,y,*extra in row['steps']:
            if tag=='join':
                z,d,s=extra
                if not all(bare.get(q)==s for q in (d,g.axis(x,z),g.axis(y,z))):
                    canonical=min(d,g.axis(x,z),g.axis(y,z))*g.N+s
                    needed.add(canonical)
        lits=tuple(sorted(needed))
        marks[len(lits)]+=1
        if lits not in recs or len(recs[lits]['steps'])>len(row['steps']):
            recs[lits]=row
result=dict(bare_physical=g.sha(raw),classes=g.sha(rc),conditional_used_for_discovery_only='7#1352',complete_shard_occurrences_by_arity=dict(marks),unique_by_arity=dict(collections.Counter(map(len,recs))),records=[dict(literals=list(k),witness=r) for k,r in sorted(recs.items())])
(b/'bare-stripped-all.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print(result['unique_by_arity'],result['complete_shard_occurrences_by_arity'])
