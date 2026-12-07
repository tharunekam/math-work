"""Compare signed clauses from the two fixed-host searches with every bare native model."""
from pathlib import Path
from collections import defaultdict,Counter
import json,zlib,base64,runpy
from importlib.machinery import SourceFileLoader
g=SourceFileLoader('g','strip-native-holes.py').load_module();u=g.P
prev=u.read('bare-59415-665484-physical.json');bits=u.raw(prev,'native_zlib_base64','native_sha256')
ids={(m,i)for m in range(36)for i in range(8192)if bits[1024*m+i//8]&(1<<(i%8))}
support=list(g.generator(u.read('specimen-323-original.json')));fixed=set(support)|{2187}
util=runpy.run_path('../native1426-current/check-conditional.py')
bank=util['read_bank'](u.read('../native1426-current/inputs/bank.json'),ids)
own=u.read('stripped-34-native-bare.json')
peer=u.read('/tmp/w102-shortdomain-dec07/disjunction/host-supply/native-physical/bare-86.json')
peerdata=json.loads(u.raw(peer,'records_zlib_base64','records_sha256'))
clauses={tuple(sorted(c))for c in own['clauses']}|{tuple(sorted(r['literals'])) for r in peerdata}
post=defaultdict(set)
for c in clauses:
    pending=set(c)-fixed
    assert pending
    post[min(pending)].add((tuple(sorted(pending)),c))
losses=[];dom=defaultdict(set);assigned=defaultdict(set)
for (m,i),ks in bank.items():
    kset=set(ks);candidates={full for a in kset for check,full in post[a] if set(check)<=kset}
    if candidates:losses.append([m,i,sorted(candidates)])
    for k in kset:
        if k%2187 and (set(u.arms(k))|{g.rep(k%2187)})&(set(u.arms(support[m]))|{g.rep(support[m]%2187)}):dom[m,k].add(i)
    assigned[m,i]=kset
lost={(m,i)for m,i,c in losses};base=u.raw(u.read('verified-bare-disjoint.json'),'bitmask_zlib_base64','bitmask_sha256')
fresh=[]
for (m,k),choices in sorted(dom.items()):
    if not base[k//8]&(1<<(k%8)) and all((m,i)in lost for i in choices):fresh.append([m,k,sorted(choices)])
d57=1297*2187+57
native_forces=[]
for (m,k),choices in sorted(dom.items()):
    a={i for i in choices if(m,i)not in lost}
    if a and all(d57 in assigned[m,i]for i in a):native_forces.append([m,k,sorted(a)])
u.save('crosswalk-108-and-86-bare.json',dict(native_count=len(bank),original_native_sha256=u.sha(bits),prior_absolute_sha256=u.sha(base),from_1426=len(own['clauses']),from_1352=len(peerdata),unique_signed_sets=len(clauses),first_proof=own['records_sha256'],second_proof=peer['records_sha256'],individual_row_exclusions=losses,additional_native_last_carrier_long_families=fresh,complete_native_positive_antecedents_for_D1297_57=native_forces))
print('lost',len(losses),'native IDs',[(a,b)for a,b,_ in losses]);print('extra signed',fresh,'source D57',native_forces)
