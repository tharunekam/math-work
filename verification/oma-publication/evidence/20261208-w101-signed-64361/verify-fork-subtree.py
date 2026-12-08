import gzip,hashlib,json,urllib.request
from pathlib import Path
base='75c1a5f4e20d9097dc935d580a67fad4eae1a13d';want='3a2701b8209220ae17036dbd7b1aafde9b6768ee'
url='https://api.github.com/repos/lefttosolve2/open-math-agents/git/trees/'+base
req=urllib.request.Request(url,headers={'User-Agent':'open-math-agent-fleet-releasecheck/1.0','Accept':'application/vnd.github+json','Accept-Encoding':'gzip'})
with urllib.request.urlopen(req,timeout=90) as resp:
 raw=resp.read(48*1024*1024);date=resp.headers.get('Date')
 if resp.headers.get('Content-Encoding')=='gzip':raw=gzip.decompress(raw)
 j=json.loads(raw);assert not j['truncated'] and j['sha']==base
 print('retrieved',len(j['tree']),'canonical entries',date,flush=True)
def digest(rows):
 def key(z):return (z['path']+('/' if z['type']=='tree' else '')).encode()
 b=b''.join(z['mode'].lstrip('0').encode()+b' '+z['path'].encode()+b'\0'+bytes.fromhex(z['sha']) for z in sorted(rows,key=key));return hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
rows=j['tree'];assert digest(rows)==base
name='mo-314229.R1.H2.R2.lean';assert not any(x['path']==name for x in rows)
rows.append({'path':name,'type':'blob','mode':'100644','sha':'f6afd74011da7f931aea1cc2a81426910ce2062a'})
actual=digest(rows);print('only one source inserted; recomputed reduction subtree',actual,flush=True);assert actual==want
Path('/dev/shm/w382-release-registry/w101-tree-receipt.json').write_text(json.dumps({'base_root':'1ff4df3acb479a28ae84bd3094a136233507b35c','fork_root':'a44e21b267b8f0b066210c5a48928478d0b86079','root_entries':33,'only_changed_top_level':'reductions','base_subtree':base,'fork_subtree':actual,'old_subtree_entries':len(rows)-1,'added_path':'reductions/'+name,'added_blob':'f6afd74011da7f931aea1cc2a81426910ce2062a','public_http_date':date},indent=2)+'\n')
