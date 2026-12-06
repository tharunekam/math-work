from pathlib import Path
import base64,hashlib,json,os,subprocess,sys,time,zlib
N=2187
SIZE=(N*N+7)//8
BOUNDS=[0,25000,225000,425000,625000,825000,925771]
def digest(data):return hashlib.sha256(data).hexdigest()
def total(data):return sum(x.bit_count() for x in data)
def read(path):return json.loads(path.read_bytes())
def pack(data):return base64.b64encode(zlib.compress(data,9)).decode('ascii')
def put(path,doc):
    data=(json.dumps(doc,separators=(',',':'))+'\n').encode()
    if path.exists():
        if path.read_bytes()!=data:raise ValueError('Conflicting immutable local checkpoint '+str(path))
    else:
        tmp=path.with_suffix('.tmp')
        tmp.write_bytes(data)
        os.replace(tmp,path)
def add(x,y):return (x%3+y%3)%3+3*add(x//3,y//3) if x or y else 0
def canon(x):return min(x,add(x,x))
def has(raw,d,t):
    a=d*N+t;return bool(raw[a//8]>>(a%8)&1)
def setbit(raw,d,t):
    a=d*N+t;raw[a//8]|=1<<(a%8)
def runmodel(work,shared,k):
    entry=work/('input'+str(k));facts=read(entry/'input.json')
    fixed=dict(facts['known_signed'])
    if facts['primary']!=k or len(fixed)!=119:raise ValueError('Conditional input')
    labs=shared/'augmented.groups';rules=shared/'absolute/signed-rules.txt'
    if digest(labs.read_bytes())!='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc':raise ValueError('Unpinned geometry partition')
    stats={};outputs={}
    for method in ['echelon','scalar']:
        folder=work/'ranges'/str(k)/method;folder.mkdir(parents=True,exist_ok=True)
        union=bytearray(SIZE);agg={s:0 for s in ['visited','disjoint','consistent_prescriptions','supports','templates']};ranges=[]
        for lo,hi in zip(BOUNDS,BOUNDS[1:]):
            stem=folder/f'{lo:06d}-{hi:06d}';rawfile=stem.with_suffix('.bin');recfile=stem.with_suffix('.json')
            if not (recfile.exists() and rawfile.exists()):
                run=subprocess.run(['nice','-n','12',str(work/method),str(entry),str(lo),str(hi),str(stem),str(labs),str(rules)],text=True,capture_output=True,timeout=5400)
                if run.returncode:raise RuntimeError(str((k,method,lo,hi,run.returncode))+run.stderr)
                print(k,method,run.stdout.strip(),flush=True)
            raw=rawfile.read_bytes();r=read(recfile)
            assert (r['begin'],r['end'],r['visited'])==(lo,hi,hi-lo) and len(raw)==SIZE and total(raw)==r['possible_cells']
            assert 0<=r['supports']<=r['disjoint']<=r['visited'] and r['templates']>=r['supports']
            for field in agg:agg[field]+=r[field]
            union=bytearray(a|b for a,b in zip(union,raw))
            ranges.append([lo,hi,digest(raw),r])
            put(stem.with_suffix('.record.json'),{'specimen':323,'condition':[1297,33],'primary':k,'method':method,
               'input':facts['nonnative_search_sha256'],'labels_sha256':digest(labs.read_bytes()),'rules_sha256':digest(rules.read_bytes()),
               'stats':r,'possible_sha256':digest(raw),'possible_zlib_base64':pack(raw)})
            hook=os.environ.get('W102_SYNC_VERIFIED_RANGE')
            if hook:subprocess.run([sys.executable,hook,'publish-range',str(k),method,str(stem.with_suffix('.record.json'))],check=True)
        if agg['visited']!=925771 or agg['disjoint']!=130954:raise ValueError('Incomplete ambient partition')
        stats[method]={'aggregate':agg,'possible_sha256':digest(union),'possible_cells':total(union),'ranges':ranges}
        outputs[method]=union
    if stats['echelon']['aggregate']!=stats['scalar']['aggregate'] or outputs['echelon']!=outputs['scalar']:
        raise ValueError('Independent all-space incidence and signed-table censuses disagree')
    upper=outputs['echelon'];native=(entry/'native-possible.bin').read_bytes();prior=(entry/'conditional.bin').read_bytes()
    if digest(native)!=facts['native_upper_sha256'] or digest(prior)!=facts['conditional_sha256']:raise ValueError('Mask identity')
    new=bytearray(prior);longs=[];shorts=[];compatible=0;already=0;viable=0
    opp=[add(x,x) for x in range(N)];rep=[min(x,opp[x]) for x in range(N)]
    for d in range(1,N):
        if rep[d]!=d:continue
        if not has(prior,d,0) and d not in fixed and d not in facts['known_nonshort'] and not has(upper,d,0) and not has(native,d,0):
            shorts.append(d);setbit(new,d,0)
        for t in range(1,N):
            if rep[t]==d:continue
            axes=sorted((d,rep[add(d,t)],rep[add(d,opp[t])]))
            if axes[0]!=d or any(a in fixed and fixed[a]!=t for a in axes):continue
            compatible+=1
            if any(has(prior,a,t) for a in axes):already+=1;continue
            tables=[has(upper,a,t) or has(native,a,t) for a in axes]
            if len(set(tables))!=1:raise ValueError('Partial signed orbit in full positive host envelopes')
            if tables[0]:viable+=1;continue
            longs.append([d,t])
            for a in axes:setbit(new,a,t)
    assert total(new)-total(prior)==3*len(longs)+len(shorts)
    assert compatible==already+viable+len(longs)
    out={'specimen':323,'condition':[1297,33],'primary':k,'sources':facts,'methods':stats,'prior_cells':total(prior),
      'possible_nonnative_sha256':digest(upper),'possible_nonnative_zlib_base64':pack(upper),'possible_native_cells':total(native),
      'eligible_long_orbits':compatible,'already_missing_long_orbits':already,'locally_supported_long_orbits':viable,
      'new_forbidden_long_orbits':longs,'new_forbidden_short_directions':shorts,'cumulative_cells':total(new),'cumulative_sha256':digest(new),
      'added_zlib_base64':pack(bytes(a^b for a,b in zip(new,prior)))}
    put(work/'output'/f'dual-all-vector-{k}.json',out)
    print('VERIFIED',k,len(longs),len(shorts),total(new),digest(new),flush=True)
    return new,prior
if __name__=='__main__':
    work,shared=map(Path,sys.argv[1:3]);(work/'output').mkdir(exist_ok=True)
    ks=[int(x) for x in sys.argv[3:]] or [1660,1664]
    result=[runmodel(work,shared,k) for k in ks]
    if ks==[1660,1664]:
        prior=bytes(a&b for a,b in zip(result[0][1],result[1][1]));new=bytes(a&b for a,b in zip(result[0][0],result[1][0]));delta=bytes(a^b for a,b in zip(prior,new))
        assert all((a&b)==a for a,b in zip(prior,new))
        doc={'specimen':323,'condition':[1297,33],'previous_common':total(prior),'previous_common_sha256':digest(prior),'new_common_cells':total(delta),
          'common_forbidden_cells':total(new),'common_sha256':digest(new),'delta_zlib_base64':pack(delta),
          'model_receipts':{str(k):digest((work/'output'/f'dual-all-vector-{k}.json').read_bytes()) for k in ks}}
        put(work/'output'/'dual-all-vector-common.json',doc);print('COMMON',total(prior),total(delta),total(new),digest(new),flush=True)
