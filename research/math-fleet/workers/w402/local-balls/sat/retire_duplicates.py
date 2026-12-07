"""Cancel only two queued W402 jobs whose exact inputs the replacement contains."""
import json,os,urllib.request
from urllib.error import HTTPError
base='https://api.github.com/repos/tharunekam/math-work/actions/runs/'
path='.github/workflows/w402-ball-resolution.yml'
headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json'}
def read(i):
 with urllib.request.urlopen(urllib.request.Request(base+str(i),headers=headers),timeout=15) as r:
  return json.load(r)
def identity(j,commit):
 return (j['path']==path and j['head_branch']=='research/math-fleet/w402' and
         j['head_sha']==commit and j['repository']['full_name']=='tharunekam/math-work')
new=read(47732487223)
assert identity(new,'da879c562426afdfaf5856d6c0ba5af1cd75f09c')
assert new['status'] in {'queued','in_progress'} or new['conclusion']=='success'
for i,commit in [(47730988197,'0bbbc709656e1977de98ed5709a0baa16b144d67'),(47732448028,'cfa1b70d6e3e01fa1ac15cd359c668c36fdcc1b0')]:
 old=read(i)
 assert identity(old,commit)
 if old['status']=='queued':
  req=urllib.request.Request(base+str(i)+'/cancel',method='POST',headers=headers,data=b'')
  try:
   with urllib.request.urlopen(req,timeout=15) as r:print(i,r.status)
  except HTTPError as error:
   if error.code!=409:raise
 else: print(i,old['status'])
