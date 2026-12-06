"""Resume every interrupted rigid case at the exact root left by the first native pass."""
import re,subprocess
from pathlib import Path
p=Path(__file__).resolve().parent
inputs=(p/'extended-rigid.in').read_text().splitlines()
prior=(p/'extended-rigid.log').read_text().splitlines()
assert len(inputs)==len(prior)==39802
pat=re.compile(r'^(\d+) (\d+) partial roots=(\d+) last=(-?\d+) interrupted=(\d+) profiles=(\d+) geometry=(\d+) cache=(\d+)$')
dest=p/'extended-continuation.log'
done={int(x.split()[0]) for x in dest.read_text().splitlines() if ' cache=' in x} if dest.exists() else set()
with dest.open('a',buffering=1) as out:
    for i,line in enumerate(prior):
        if i in done:continue
        if ' partial ' not in line: continue
        m=pat.fullmatch(line); assert m and i==int(m[1]) and int(m[4])+1==int(m[5])
        r=subprocess.run([str(p/'rigid'),'100000000',m[5]],input=(inputs[i]+'\n').encode(),stdout=subprocess.PIPE,check=True)
        data=r.stdout.decode().strip()
        assert data.startswith(str(i)+' ') and ' cache=' in data
        out.write(data+'\n')
        if ' witness ' in data: print(data,flush=True);break
