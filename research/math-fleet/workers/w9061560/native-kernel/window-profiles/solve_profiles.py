"""Create positive-window certificates for each of the fifteen already-partitioned seed colorings."""
from datetime import datetime,timezone
from pathlib import Path
import gzip
import json
import os
import shutil
import subprocess
import sys
import time

d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'solver'))
from render_balanced import BASE,extra
from replay_windows import replay
out=d/'ordinary'/'profiles';out.mkdir(exist_ok=True)
for k in (12,14,13,11,10,8,9,6,7,5,4,3,2,1,0):
    units=out/f'profile{k}.units'
    cert=out/f'profile{k}.windows'
    receipt=out/f'profile{k}.json'
    if receipt.exists() and cert.with_suffix('.windows.gz').exists():continue
    units.write_text(''.join(f'{x} {1 if v else -1}\n' for x,v in (BASE+extra(k))))
    if cert.exists() and cert.stat().st_size and cert.stat().st_size % 2 == 0:
        print('replaying previous raw search output', k, flush=True)
    elif k==12:
        shutil.copyfile(d/'ordinary/seed12-probe.windows',cert)
    else:
        while shutil.disk_usage(d).free < 25*1024**2:
            time.sleep(45)
        t=time.monotonic()
        proc=subprocess.run([d/'ordinary/positive_window_probe',units,cert,'2100000','probe'],
                            capture_output=True,text=True)
        print('search',k,proc.returncode,round(time.monotonic()-t,2),proc.stdout.strip(),flush=True)
        if proc.returncode==4:continue
        proc.check_returncode()
    r=replay(units,cert)
    while shutil.disk_usage(d).free < 3*cert.stat().st_size + 1024*1024:
        time.sleep(15)
    compressed=cert.with_suffix('.windows.tmp.gz')
    with cert.open('rb') as a, compressed.open('wb') as dest:
        with gzip.GzipFile(fileobj=dest,mode='wb',compresslevel=3,mtime=0) as b:
            shutil.copyfileobj(a,b)
    with gzip.open(compressed,'rb') as b:
        import hashlib
        h=hashlib.sha256()
        for chunk in iter(lambda:b.read(65536),b''):h.update(chunk)
        assert h.hexdigest()==r['trace_sha256']
    compressed.replace(cert.with_suffix('.windows.gz'))
    receipt.write_text(json.dumps(r,indent=2)+'\n')
    cert.unlink()
    print('replayed',k,r['nodes'],r['blue_terminal_windows'],flush=True)
