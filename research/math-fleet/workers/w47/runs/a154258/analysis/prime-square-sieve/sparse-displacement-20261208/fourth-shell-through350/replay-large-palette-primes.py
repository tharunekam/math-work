"""Independent elliptic and terminal-prime replay with one record in memory at a time."""
from ast import literal_eval
import hashlib,importlib.util,json,subprocess,time
from pathlib import Path
p=Path(__file__).resolve().parent;out=p/'out';d=next((p/'git').rglob('proth-simultaneous.json')).parent
base=next(r for r in json.loads((d/'proth-simultaneous.json').read_bytes()) if r['B']==128)
m=int(base['m']);assert pow(base['w'],(m-1)//2,m)==m-1
f=[0,1]
while f[-1]<=m*m+2*m:f.append(f[-1]+f[-2])
spec=importlib.util.spec_from_file_location('curves',d/'certify-competing-residuals.py');curves=importlib.util.module_from_spec(spec);spec.loader.exec_module(curves)
cache=out/'B128-independent-per-prime';cache.mkdir(exist_ok=True)
stack=[str((p/'pari/root/usr/bin/gp').resolve()),'-fq','-s','16M','-D','parisizemax=96M','-D','datadir='+str((p/'pari/root/usr/share/pari').resolve())]
def text(seq):return '['+','.join(text(x) if isinstance(x,list) else str(int(x)) for x in seq)+']'
def sha(data):return hashlib.sha256(data).hexdigest()
snap=out/'B128-axes-through350'
prior=json.loads((out/'B128-axis-through150-receipt.json').read_bytes())
prior={r['sha256']:r for r in prior['proofs']}
accepted=[]
for path in sorted(snap.glob('squared-*.json')):
    content=path.read_bytes();h=sha(content);row=json.loads(content)
    n=int(row['prime']);i=row['index'];k=row['alternative']; dest=cache/path.name
    assert i!=k and f[i]%2==f[k]%2 and n==m*m+f[i]**2-f[k]**2 and n>2 and n%2
    if h in prior:
        r=prior[h];accepted.append({'file':path.name,'sha256':h,'prime':str(n),'links':r['links'],'operations':r['affine_operations'],'origin':'918c20edd131f664b4b6c87262c0c97faa5f4ddd and e52bdac76fdbc37eaa843faec6d3cd0baf0bd74a','exit':0});continue
    if dest.exists():
        r=json.loads(dest.read_bytes())
        if r.get('sha256')==h and r.get('exit')==0:accepted.append(r);continue
    raw=row['raw_PARIGP_steps']
    for retry in range(4):
        q=subprocess.run(stack,input=('print(primecertisvalid('+text(raw)+'))\nquit\n').encode(),capture_output=True)
        if q.returncode==0 and q.stdout==b'1\n' and not q.stderr:break
    else:raise RuntimeError((path.name,q.returncode,q.stdout[-150:],q.stderr[-150:]))
    chain=[];args=[];cur=n
    for z,tr,s,a,(x,y) in raw:
        z,tr,s=map(int,(z,tr,s));assert z==cur and s>0 and (z+1-tr)%s==0
        cur=(z+1-tr)//s;chain.append((z,cur));args.append(' '.join(map(str,['R',z,tr,s,a,x,y])))
    leaves={};curves.make_lucas(cur,leaves);curves.verify_lucas(cur,leaves)
    native=subprocess.run([str((p/'ec-replay').resolve())],input=('\n'.join(args)+'\n').encode(),capture_output=True,check=True)
    values=native.stdout.splitlines();assert not native.stderr and len(values)==len(chain)
    ops=0
    for line,expected in zip(values,chain):
        a=line.split();assert len(a)==7 and tuple(map(int,a[:2]))==expected;ops+=int(a[-1])
    r={'file':path.name,'sha256':h,'prime':str(n),'links':len(chain),'operations':ops,'terminal_pratt_nodes':len(leaves),'validation':'primecertisvalid plus independent GMP affine replay and recursively factored terminal Lucas prime','exit':0}
    dest.write_text(json.dumps(r,indent=2)+'\n');accepted.append(r)
    if len(accepted)%16==0:print('validated',len(accepted),path.name,flush=True)
result={'additional_primes':len(accepted),'all_with_baseline':21+len(accepted),'all_additional_links':sum(row['links'] for row in accepted),
        'all_additional_operations':sum(row['operations'] for row in accepted),'prior_native_accepted':len(prior),
        'prime_records':accepted,'gp_command':stack,'GMP_binary_sha256':sha((p/'ec-replay').read_bytes()),'exit':0}
full=json.loads((out/'B128-through350-full-search.json').read_bytes())
palette=set(map(int,(out/'B128-through350-primes.txt').read_text().split()))
old=set(int(x['r']) for x in next(r for r in json.loads((d/'prime-residual-candidates.json').read_bytes())['roots'] if r['B']==128)['groups'])
assert len(old)==21 and palette==old|{int(r['prime']) for r in accepted} and full['total_palette']==len(palette)
result['full_search_receipt_sha256']=sha((out/'B128-through350-full-search.json').read_bytes())
result['exact_distinct_coverage']=full['distinct_originals_covered']
(out/'B128-through350-streamed-native.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['all_with_baseline'],result['exact_distinct_coverage'],result['all_additional_links'],result['all_additional_operations'],flush=True)
