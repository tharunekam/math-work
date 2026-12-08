import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path
label = sys.argv[1]
args = ['./ecm-gmp', *sys.argv[2:]]
t = time.perf_counter()
with Path(label + '.tsv').open('w') as outfile:
    r = subprocess.run(['nice', '-n', '10', *args], stdout=outfile, check=False)
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
Path(label + '-resource.json').write_text(json.dumps(dict(argv=args, exit=r.returncode, real_seconds=time.perf_counter()-t,user_cpu=usage.ru_utime,system_cpu=usage.ru_stime,peak_rss_kib=usage.ru_maxrss),indent=2)+'\n')
raise SystemExit(r.returncode)
