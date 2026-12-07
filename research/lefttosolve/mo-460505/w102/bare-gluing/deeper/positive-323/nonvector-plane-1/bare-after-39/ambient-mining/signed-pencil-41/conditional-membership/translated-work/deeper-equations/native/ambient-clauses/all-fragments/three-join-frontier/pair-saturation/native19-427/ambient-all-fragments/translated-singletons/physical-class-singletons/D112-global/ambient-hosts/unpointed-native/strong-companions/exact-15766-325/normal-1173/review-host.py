"""Independent journal and JavaScript verification of one complete physical host, plus its exact signed projection."""
import hashlib,json,subprocess,sys
from itertools import chain
from pathlib import Path
p=Path(__file__).resolve().parent; base=p.parent; frozen=base/'verified-15766'
host=int(sys.argv[1]);order=[112844,111334,1205,1208];assert host in order
coord=json.loads((p/'signed-coordinates.json').read_bytes())
records={int(k):v for k,v in coord.items()};ids=sorted(i for i,d in records.items() if d['host']==host)
inputs=[p.parents[2]/'restored-native-pilot/full-unpointed.txt',p.parents[1]/'native-new-short/constraints.txt',p.parents[1]/'native-new-short/signed-families.txt']
prefix=json.loads((p/'original-41-roots.json').read_bytes())
cpp=subprocess.check_output([sys.executable,p/'audit-journals.py',p,p/'verify-frontiers',*inputs,*map(str,ids)]).decode().splitlines()
assert len(cpp)==len(ids)
js=[]
for i in ids:
    cold=p/str(i)/'node-independent.json'
    verdict=json.loads(cold.read_bytes()) if cold.exists() else json.loads(subprocess.check_output(['node',frozen/'check-preorder.mjs',*inputs,p/str(i)/'full.bin',str(i)]))
    j=json.loads((p/str(i)/'proof.json').read_bytes());c=next(x for s in cpp if (x:=json.loads(s))['id']==i)
    assert j['raw_sha256']==verdict['preorder_sha256']==c['full_sha256']
    assert verdict['nodes']==j['size']==c['nodes'] and verdict['empty_mandatory_domains']==c['leaves']==j['direct_cpp_replay']['empty_groups']
    js.append({'id':i,**verdict})
f=inputs[-1].read_text().splitlines();n=int(f[0]);key=[int(s.split()[0]) for s in f[1:n+1]]
tables={}
for s in f[n+3:]:
    a=list(map(int,s.split()));i,h,q,count=a[:4]
    assert len(a)==4+count*3
    if i in records:tables[i]=[tuple(key[k] for k in a[4+j*3:7+j*3]) for j in range(count)]
source=json.loads((frozen/'rank-six-and-281.json').read_bytes())['signed_281_to_row_options']
possible={i:set() for i in records}
for t,options in source.items():
    for normal,i,s in options:
        if i in possible:
            assert normal==1173
            possible[i].add(s)
family={i:set(chain.from_iterable(tables[i][j] for j in possible[i])) for i in records}
hosts={i:o['host'] for i,o in records.items()}
before=[i for i in records if order.index(hosts[i])>=order.index(host)]
after=[i for i in before if hosts[i]!=host]
old=set().union(*(family[i] for i in before));new=set().union(*(family[i] for i in after))
d_old=set().union(*(set(records[i]['D281']) for i in before));d_new=set().union(*(set(records[i]['D281']) for i in after))
known={45,263,281,299}
def add(x,y):
    return sum((((x//3**k)%3+(y//3**k)%3)%3)*3**k for k in range(7))
def neg(x):return add(x,x)
def rep(x):return min(x,neg(x))
lost=[]
for k in sorted(old-new):
    d,t=divmod(k,2187)
    arms=sorted([d,rep(add(d,t)),rep(add(d,neg(t)))])
    assert t and d==arms[0] and len(set(arms))==3
    h=rep(t);w=sorted(known.intersection(arms+[h]));assert w
    lost.append({'key':k,'axis':d,'total':t,'arms':arms,'hole':h,'native_nonshort_witnesses':w,'former_carriers':[i for i in before if k in family[i]]})
st=[json.loads(x) for x in cpp]
result={'specimen':323,'assumptions':{'D112':1637,'D889':261,'only_remaining_normal':1173},'excluded_geometric_host':host,'original_marks':ids,
        'earlier_hosts_in_strip':order[:order.index(host)],'remaining_host_order':order[order.index(host)+1:],
        'prior_mark_count':len(before),'remaining_mark_count':len(after),'remaining_original_marks':sorted(after),
        'initial_resume_prefixes_checked':sum(len(o['open_paths']) for o in prefix if o['id'] in ids),
        'decisions':sum(x['nodes'] for x in js),'terminal_empty_domains':sum(x['empty_mandatory_domains'] for x in js),
        'additional_distinct_last_carrier_long_families':lost,'lost_D281':sorted(d_old-d_new),'remaining_D281':sorted(d_new),
        'signed_only_terminals':sum(json.loads((p/str(i)/'proof.json').read_bytes())['direct_cpp_replay']['leaves_with_unsigned_candidate'] for i in ids),
        'cold_cpp_journals':st,'cold_node_full_replays':js,'antecedent_impossible':not after}
assert sum(x['physically_reconstructed_continuation_paths'] for x in st)>=result['initial_resume_prefixes_checked']
(p/f'host-{host}-complete.json').write_text(json.dumps(result,indent=2)+'\n')
print(host,len(ids),result['decisions'],result['terminal_empty_domains'],len(lost),result['lost_D281'],len(after),flush=True)
