"""Run the opening 48 five-term strict prefixes; the hosted first shard resumes at 48."""
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import time
from depth15_strict_hosted import PLAN_FILE,PRICE,check_sources,digest,native,path,prefixes

config=json.loads(PLAN_FILE.read_text())
check_sources(config)
_,seeds=prefixes(5,PRICE)
assert digest(seeds)==config['pool_sha256']
first,last=config['ranges'][0]
assert first==0 and last>=48
counts=[0]*11
start=time.monotonic()
for seed in seeds[:48]:
    levels,example=native(15,PRICE,seed)
    assert levels[5]==1 and example is None
    counts=[a+b for a,b in zip(counts,levels[5:])]
elapsed=round(time.monotonic()-start,3)
compiler=subprocess.check_output(['c++','--version'],text=True).splitlines()[0]
binary=sha256(Path('depth15_pair_replay').read_bytes()).hexdigest()
local={'range':[0,48],'counts_from_depth5':counts,'active_seconds':elapsed,
       'compiler':compiler,'binary_sha256':binary,'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
receipt={'epoch':config['epoch'],'fixed_strict_price':str(PRICE),'range':[first,last],
         'next_seed':48,'counts_from_depth5':counts,'pool_sha256':config['pool_sha256'],
         'source_sha256':config['source_sha256'],'complete':False,'active_seconds':elapsed,
         'compiler':compiler,'binary_sha256':binary,'local_prefix':local}
path(0).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(local))
