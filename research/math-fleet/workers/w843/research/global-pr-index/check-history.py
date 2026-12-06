import runpy,sys,tempfile,os
from pathlib import Path
from unittest.mock import patch
path=Path(__file__).resolve().parent/'index.py'
with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
 os.chdir(tmp);mod=runpy.run_path(str(path))
lookup=mod['canonical_history'];required=mod['physical_history_required'];head='a'*40
def fail(_):raise RuntimeError('gh: Server Error (HTTP 500)')
def gql(q):
 assert 'history(first:1,path:"proofs/x.lean")' in q and 'object(oid:"'+head+'")' in q
 return {'object':{'oid':head,'history':{'nodes':[{'oid':'b'*40}]}}}
with patch.dict(lookup.__globals__,gh=lambda a:b'[]',gql=fail):
 assert lookup(head,'proofs/x.lean')==([], 'commit-list')
with patch.dict(lookup.__globals__,gh=fail,gql=gql):
 assert lookup(head,'proofs/x.lean')==(['b'*40], 'commit-history')
with patch.dict(lookup.__globals__,gh=fail,gql=fail):
 assert lookup(head,'proofs/x.lean')[0] is None
for value,want in [([],False),(['b'*40],True),(None,True)]:
 assert required({'canonical_main_history':{'p':value}})==want
assert len(set(mod['TARGETS']))==8
print('Checked eight unique paths, two complete history routes, failure preservation and direct-head fallback.')
