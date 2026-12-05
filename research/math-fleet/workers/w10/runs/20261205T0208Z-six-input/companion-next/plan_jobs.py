"""Validate a full launch or selective chart retry before passing it to Actions."""
from pathlib import Path
import json,re,sys

def plan(path):
    spec=json.loads(path.read_text())
    assert isinstance(spec,list) and 1<=len(spec)<=24
    seen=set();jobs=[]
    for row in spec:
        level,part=row['level'],row['part']
        assert type(level) is type(part) is int and level in (6,7) and 0<=part<12 and (level,part) not in seen
        seen.add((level,part));size=2*level*(level-1)+1
        only=row.get('only',[])
        assert isinstance(only,list) and len(only)==len(set(only))
        for sel in only:
            assert isinstance(sel,str) and re.fullmatch(r'\d+:[0-3]',sel)
            idx=int(sel.split(':')[0]);assert 0<=idx<size and idx%12==part
        vt=row.get('vector_seconds',420);st=row.get('shard_seconds',2100)
        assert type(vt) is type(st) is int and 1<=vt<=st<=2400
        jobs.append(dict(level=level,part=part,only=','.join(only),vector_seconds=vt,shard_seconds=st))
    return {'include':jobs}
if __name__=='__main__': print(json.dumps(plan(Path(sys.argv[1])),separators=(',',':')))
