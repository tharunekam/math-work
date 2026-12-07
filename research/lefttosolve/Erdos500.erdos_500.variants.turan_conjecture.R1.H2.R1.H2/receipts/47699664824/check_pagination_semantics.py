"""Check the immutable lookup retry and demonstrate the limits of a live merged-roster cursor."""
from copy import deepcopy
import importlib.util
import io
import json
import os
from pathlib import Path
from unittest.mock import patch

root=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('resume',root/'resume_w390_heads.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
shared=c.load_shared(root/'pr_head_paths.py')
stage={'stage':'recent_merged','cursor':'after-pull-901','page':7,'since':'2026-12-06T18:23:25Z','update_floor':None}
seed={'controls':{'started_utc':stage['since']}}
now='2026-12-07T00:30:00Z'
def node(number,stamp):
    return {'number':number,'headRefOid':f'{number:040x}','baseRefOid':'b'*40,'baseRefName':'main',
            'state':'MERGED','updatedAt':stamp,'mergedAt':stamp}
def page(nodes,cursor,more):
    return {'nodes':nodes,'pageInfo':{'hasNextPage':more,'endCursor':cursor}}
message='Something went wrong while executing your query on 2026-12-07T00:29:46Z.'
bad={'errors':[{'message':message}]}
def good(head):
    return {'data':{'repository':{'h0':{'oid':head,'candidate':None}},'rateLimit':{'remaining':100}}}
class PageRemote:
    def __init__(self,connection,lookup):
        self.connection=connection
        self.lookup=lookup
    def page(self,state,order,direction,cursor):
        assert (state,order,direction)==('MERGED','UPDATED_AT','DESC')
        return self.connection[cursor]
v=node(902,'2026-12-06T22:00:00Z')
frozen={'after-pull-901':page([v],'after-pull-902',True)}
def run(responses,expected_waits,expected_exc=None,deadline=False):
    cache=c.VersionCache()
    state=deepcopy(stage)
    rpc=c.Remote(shared,2)
    calls=[io.BytesIO(json.dumps(x).encode()) for x in responses]
    sleeps=[]
    def wait(secs):
        sleeps.append(secs)
        if deadline and secs:
            raise c.OutOfTime
    with patch.dict(os.environ,{'GH_TOKEN':'synthetic'}),patch.object(c,'urlopen',side_effect=calls) as fetch,patch.object(rpc,'wait',wait):
        try:
            result=c.scan_page(state,seed,PageRemote(frozen,rpc.lookup),cache,now)
        except (RuntimeError,c.OutOfTime) as exc:
            assert expected_exc is type(exc)
            result=None
        else: assert expected_exc is None
        assert len(fetch.call_args_list)==len(responses)
        assert len({req.args[0].data for req in fetch.call_args_list})==1
        assert json.loads(fetch.call_args_list[0].args[0].data)['variables']['h0']==v['headRefOid']
        assert sleeps==expected_waits
    assert state==stage and not cache
    return result

assert run([bad]*5,[0,1,2,4,8],RuntimeError) is None
assert run([bad],[0,1],c.OutOfTime,deadline=True) is None
r=run([bad,good(v['headRefOid'])],[0,1])
assert r['next']['cursor']=='after-pull-902' and r['next']['page']==8
assert [n[0] for n in r['checked']]==[902]
# If a later merged PR is updated, GitHub orders it before the previous cursor.
# Continuing from the stale anchor then finds only the tail. Starting at the top finds both.
vnew=node(902,'2026-12-07T00:29:59Z')
anchor=node(901,'2026-12-06T22:30:00Z')
tail=node(903,'2026-12-06T21:00:00Z')
moved={None:page([vnew,anchor],'after-pull-901',True),'after-pull-901':page([tail],None,False)}
roster=PageRemote(moved,lambda ids:{h:None for h in ids})
stale=c.scan_page(stage,seed,roster,c.VersionCache(),now)
fresh=c.scan_page(dict(stage,cursor=None,page=0),seed,roster,c.VersionCache(),now)
assert [n[0] for n in stale['checked']]==[903]
assert [n[0] for n in fresh['checked']]==[902,901]
print(json.dumps({'passed':4,'source':'ea302a9c3953e42e4891349d4c24c0c38978e89b','synthetic_cases':['five HTTP-200 failures preserve original stage and cache','deadline during backoff leaves page uncommitted','successful retry pins identical head and yields exactly one next cursor','updated merged PR can cross a saved cursor and is recovered by querying the head of the live roster'],'real_archive':'Authenticated CLI restore on archive 16017777825 independently appended open_all refresh marker 614; details in workflow-replay.log.'},indent=2))
