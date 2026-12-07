from pathlib import Path
import json, hashlib, subprocess, sys
pins = json.loads('''{"data/catalog.json":"9c9b1d20803851094031450fef9edfa7c1ff393a","data/extra.json":"59b2553869490d189666e27e2829ef474745ade8","data/extra2.json":"f1023327246b38c6ee483d1b18d4270071dc0b2d","data/extra3.json.gz":"7668ef6da2e272c866a4a99fba4a81da7de9c635","tools/check.sh":"6098833f653126b3398d5827a352e3c171291b22","tools/lint.py":"1de1860775096b64aa201a05483e73a5b8309d61","statements/mo-489584.lean":"a8ebae40168d79b9e4967653916a8150b6326c22","proofs/mo-489584.lean":"1ad430a61003a48b67b7895773546f6cc3b422c2"}''')
for p, expected in pins.items():
    actual = subprocess.check_output(['git','hash-object',p],text=True).strip()
    if actual != expected:
        raise ValueError((p,actual,expected))
print('All eight immutable source, statement, tool and data blobs match.',flush=True)
paths = ['data/extra2.json','data/extra3.json.gz']
query = 'select(length == 2 and (.[0] | length == 3) and .[0][0] == "rows" and .[0][2] == 0) | [.[0][1], .[1]]'
ids=[]
counts=[]
for n,p in enumerate(paths):
    z=None
    if n == 1:
        z=subprocess.Popen(['gzip','-dc',p],stdout=subprocess.PIPE)
    cmd=['jq','--stream','-c',query] + ([] if z else [p])
    proc=subprocess.Popen(cmd,stdin=z.stdout if z else None,stdout=subprocess.PIPE,text=True)
    if z: z.stdout.close()
    count=0
    for line in proc.stdout:
        index, item=json.loads(line)
        if index != count or (n==0 and not isinstance(item,str)) or (n==1 and not isinstance(item,(str,int))):
            raise ValueError((p,index,count,type(item)))
        ids.append(item if n==0 else f'mo-{item}')
        count+=1
    if proc.wait() or (z and z.wait()) or not count:
        raise ValueError('Incomplete source index '+p)
    counts.append(count)
    print(p,count,flush=True)
def digest(path):
    d=hashlib.sha256()
    with open(path,'rb') as f:
        for block in iter(lambda:f.read(262144),b''): d.update(block)
    return d.hexdigest()
payload=json.dumps(ids,separators=(',',':')).encode()
key=' '.join(digest(x) for x in ['tools/lint.py']+paths).encode()
cache=Path('/tmp/w852-coin-edited-0155/exact-all-ids.cache')
cache.write_bytes(b'\n'.join([key,hashlib.sha256(payload).hexdigest().encode(),payload]))
assert 'mo-489584' in ids
command=['python3','-I','tools/lint.py','proofs/mo-489584.lean','data/catalog.json','--id-cache',str(cache)]
run=subprocess.run(command,capture_output=True,text=True)
print(run.stdout,run.stderr,flush=True)
row=dict(base='16e438e77541d2c9e8a770699e96e300121fc246',pins=pins,cache_coverage=counts,payload_sha256=hashlib.sha256(payload).hexdigest(),command=command,exit=run.returncode,stdout=run.stdout,stderr=run.stderr)
Path('stream-lint-receipt.json').write_text(json.dumps(row,indent=2)+'\n')
sys.exit(run.returncode)
