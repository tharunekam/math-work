"""Archive independently replayed positive-AP cases and certify each historical transfer by explicit unit steps."""
from pathlib import Path
from hashlib import sha256
import gzip,json,os,sys,zipfile
out=Path(sys.argv[1]);tag=sys.argv[2];indices=list(map(int,sys.argv[3:]))
h=lambda b:sha256(b).hexdigest()
root=(out/'roots.json').read_bytes();assert h(root)=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
roots=json.loads(root)
form=Path(os.environ.get('W117_ORIGINAL_FORMULA','/workspace/scratch/3a5d334baf73/green17-frontier6/input/inputs/formula.cnf')).read_bytes()
assert h(form)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
original=[list(map(int,l.split()[:-1])) for l in form.decode().splitlines()[1:]]
earlier=[[-171,-204,-230,-249,-255,-262],[-121,-151,-160,-208,-233,-247,-249,-262]]
bare_original=os.environ.get("W117_BARE_ORIGINAL")=="1"
base=original if bare_original else original+earlier
def trace(initial,required):
    values=set(initial); unit=[]
    if not set(required)<=values:
        while True:
            before=len(values)
            for idx,row in enumerate(base,1):
                if any(x in values for x in row): continue
                unset=[x for x in row if -x not in values]
                assert unset
                if len(unset)==1:
                    v=unset[0];values.add(v);unit.append([idx,v])
                    if set(required)<=values:break
            if set(required)<=values:break
            if before==len(values):raise ValueError([initial,required,values])
    facts=set(initial)
    for idx,x in unit:
        row=base[idx-1];assert all(v not in facts for v in row)
        assert [v for v in row if -v not in facts]==[x];facts.add(x)
    assert set(required)<=facts
    return unit
items=[];covered=set();archive=out/(tag+'.zip')
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as z:
    for i in indices:
        d=out/'checked';r=json.loads((d/(str(i)+'.json')).read_bytes())
        assert r['index']==i
        z.write(d/(str(i)+'.json'),str(i)+'.json')
        item={'index':i,'guard':r['candidate']['g'],'status':r['result']['status'],'visits':r['result']['n']}
        if item['status']=='original-only-exclusion':
            f=d/(str(i)+'.u16.gz');b=f.read_bytes();raw=gzip.decompress(b)
            assert h(raw)==r['result']['sha'] and len(raw)//2==r['result']['replay']['nodes']==item['visits']
            z.writestr(f.name,b)
            item.update(source_sha256=h(raw),conflicts=r['result']['replay']['conflicts'])
            transfers=[]
            for target in r['candidate']['target']:
                hints=trace(roots[target],item['guard'])
                transfers.append({'id':target,'unit_steps':hints})
                covered.add(target)
            item['transfer_file']=str(i)+'-transfers.json'
            z.writestr(item['transfer_file'],json.dumps(transfers,separators=(',',':'))+'\n')
            item['covered']=[t['id'] for t in transfers]
        items.append(item)
doc={'selection':'18ce366732505651d1046713bb5ba16184981be8','starting_ledger':'b59ce8acd0a87c324f005538e5e2f1a26857e364','starting_count':1240,'source_sha256':h(form),'roots_sha256':h(root),'optional_preexisting_global_units':{'clause21603':{'lits':earlier[0],'source':'5dec87028016d528cc7bbb5855ff2abfee4be0a8'},'clause21604':{'lits':earlier[1],'source':'b59ce8acd0a87c324f005538e5e2f1a26857e364'}},'entries':items,'covered':sorted(covered),'archive_sha256':h(archive.read_bytes())}
if bare_original:
    doc['optional_preexisting_global_units']={}
    doc['transfer_basis']='exactly the 21602 original CNF rows'
doc['selection']=os.environ.get('W117_PROPOSAL_COMMIT',doc['selection'])
doc['starting_ledger']=os.environ.get('W117_BASELINE_COMMIT',doc['starting_ledger'])
doc['starting_count']=int(os.environ.get('W117_BASELINE_COUNT',doc['starting_count']))
doc['proposal_path']=os.environ.get('W117_PROPOSAL_PATH','positive-cohorts/proposals-from-1240.json')
(out/(tag+'.json')).write_text(json.dumps(doc,indent=2)+'\n')
print(tag,len(covered),sorted(covered),flush=True)

