"""Check cross-author and same-author duplicate handling using the upstream GET response formats."""
import io,json
from unittest.mock import patch
from urllib.parse import urlsplit,parse_qs
from publication import earlier
target='reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.lean'
def check(entries, queue):
    seen=[]
    def read(request,timeout):
        parsed=urlsplit(request.full_url);api=parsed.path.rsplit('/',1)[1];args=parse_qs(parsed.query)
        assert args['paths']==[target];exclude=args.get('by',[None])[0];seen.append((api,exclude))
        if api=='pending':
            candidates=[r for r in entries if r['by']!=exclude]
            doc={'earliest':{target:min(candidates,key=lambda r:r['pr'])} if candidates else {}}
        else:
            assert exclude is None
            doc={'live':True,'earliest':{target:queue} if queue else {}}
        return io.BytesIO(json.dumps(doc).encode())
    with patch('publication.urlopen',side_effect=read): matches=earlier([target])
    assert seen==[('pending','tharunekam'),('pending','lefttosolve2'),('queue',None)]
    return matches.get(target)
mine={'pr':1,'by':'tharunekam'};other={'pr':2,'by':'other'};org={'pr':3,'by':'lefttosolve2'}
assert check([mine],None)['record']==mine
assert check([org],None)['record']==org
assert check([other],None)['record']==other
assert check([mine,other,org],None)['record']==mine
assert check([],{'seq':36119,'handle':'tharunekam'})['source']=='queue'
assert check([],None) is None
print(json.dumps({'owner_single_pr':True,'upstream_author_single_pr':True,'other_author_single_pr':True,
                  'earliest_across_exclusions':True,'owner_signed_receipt':True,'available_target':True}))
