from pathlib import Path
import json,sys,subprocess,hashlib,time
p=Path(__file__).resolve().parent
for name in [*json.loads((p/'product-endpoint-order.json').read_bytes()),'EndpointPair']:
    f=p/(name+'.receipt.json')
    if f.exists():
        j=json.loads(f.read_bytes())
        s=p/(name+'.lean');obj=p/(name+'.olean');log=p/(name+'.log')
        if j['accepted'] and obj.is_file() and all(hashlib.sha256(fp.read_bytes()).hexdigest()==j[k] for fp,k in [(s,'source_sha256'),(obj,'olean_sha256'),(log,'stdout_sha256')]):
            continue
    before=time.monotonic()
    with (p/(name+'.verifier.txt')).open('w') as out:
        ret=subprocess.run([sys.executable,'-u',str(p/'run-endpoint.py'),name],cwd=p,stdout=out,stderr=subprocess.STDOUT)
    print(name,ret.returncode,round(time.monotonic()-before,2),flush=True)
    if ret.returncode:sys.exit(ret.returncode)
