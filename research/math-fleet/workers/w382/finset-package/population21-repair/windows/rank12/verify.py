"""Replay every rank-12 suffix and check the exceptional fronts in physical coordinates."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from hashlib import sha256
import csv, io, lzma, re, subprocess, tempfile

def clean(w,width):
    return not any(w&(w>>d)&(w>>(2*d))&(w>>(3*d)) for d in range(1,(width-1)//3+1))
def verify():
    here=Path(__file__).resolve().parent
    raw=lzma.decompress((here/'rank12.tsv.xz').read_bytes())
    assert sha256(raw).hexdigest()=='154d9c8eec326194e743612bcfed94968a2dcfa44964f72d201850613cf462dd'
    rows=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(io.StringIO(raw.decode()),delimiter='\t')]
    words={s for s in range(1<<23) if s.bit_count()==12 and clean(s,23)}
    assert len(words)==len(rows)==15584 and words=={r['suffix'] for r in rows}
    extra={}
    for r in rows:
        suffix=r['suffix'];fixed=suffix<<22; bad=r['failed_singletons']
        if r['bare']:
            assert not r['physical_right20']
            continue
        witness=r['physical_right20']
        assert witness<1<<45 and witness.bit_count()>=20 and clean(fixed|(witness<<45),90)
        sites=[i for i in range(22) if bad>>i&1]
        fronts=[]
        for selection in combinations(sites,9):
            front=sum(1<<i for i in selection)
            if clean(fixed|front,45):fronts.append(front)
        assert len(fronts)==r['residual_fronts']
        if fronts:extra[suffix]=sorted(fronts)
    assert extra=={749931:[10715,14797,141719,141723,141725]}
    assert all(f&10240==10240 for f in extra[749931])
    assert Counter(r['max_front'] for r in rows)=={0:15125,1:458,2:1}
    assert all(not r['leftover'] for r in rows)
    assert sum(r['tried'] for r in rows)==23039
    base=(here.parent/'rank13'/'replay.cpp').read_bytes()
    assert sha256(base).hexdigest()=='29038789cae3a7e429422ea2fc1b2964dd3d906a5b5f607314a11283340b29b1'
    source,=here.parent.parent.glob('Erdos142*.lean')
    page,=[l for l in source.read_text().splitlines() if l.startswith('private def page (i')]
    pages=[int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)',page)]
    tables=bytes((pages[n//128]>>(12*(n%128)))%16 for n in range(4096))
    assert sha256(tables).hexdigest()=='b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1'
    with tempfile.TemporaryDirectory() as temp:
        p=Path(temp);(p/'short-cap12.bin').write_bytes(tables)
        cpp=p/'replay.cpp'
        prefix,mark,_=base.partition(b'int main(')
        assert mark
        cpp.write_bytes(prefix+(here/'refine.cpp').read_bytes())
        subprocess.run(['c++','-std=c++20','-O3',str(cpp),'-o',str(p/'replay')],check=True)
        assert subprocess.check_output([str(p/'replay')],cwd=p)==raw
    subprocess.run([__import__('sys').executable,str(here/'pair.py')],check=True)
    print('15,584 suffixes. Of these 15,125 pass alone, 458 need at most one extra site, and one needs at most two. All five unresolved physical fronts of that suffix contain sites 11 and 13.',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    verify()
