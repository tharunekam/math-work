"""Replay signed native pencil ranges and reconstruct each cumulative possible-cell bitmap independently."""
import argparse
from array import array
from base64 import b64decode
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import zlib

def need(b, message):
    if not b: raise ValueError(message)

def read(p):return json.loads(Path(p).read_bytes())

def count(a):return sum(v.bit_count()for v in a)

def main(a):
    linear=runpy.run_path(str(a.geometry)); check=runpy.run_path(str(a.check_traces))['verifier']; base=read(a.baseline); C=base['coordinate_catalogue']; flags=a.flags.read_bytes();absolute=bytearray(a.absolute.read_bytes()); sha=lambda x:sha256(x).hexdigest();need(sha(flags)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0' and sha(absolute)==base['absolute_signed_sha256'],'Wrong input ledger')
    U=bytearray(len(absolute)); N=2187; times=array('I',[0])*(N*N); occupied,original=linear['initial'](C); before=0; total=0; hosts={};domains={};outcomes=[]
    for i,(s,arms,line)in enumerate(original):
        blocked={r['id']for r in base['exclusions_from_cap']if r['i']==i};blocked.update(idx for j,idx in base['additional_three_plane_rows']if j==i)
        row=base['previous_rows_by_support'][i];bits=b64decode(row['survivor_bitmap']); eligible=[]
        for j,(short,cells)in enumerate(linear['placements'](s,arms,line,occupied),1):
            total+=1
            if j in blocked or not(bits[(j-1)//8]&(1<<((j-1)%8))):continue
            before+=1
            for d,t in cells:
                k=N*d+t;times[k]+=1;U[k//8]|=1<<(k%8)
            if i in a.supports:
                hosts[i,j]={'support':i,'id':j,'space':sorted(d for d,t in cells),'short':sorted(short),'cells':sorted(cells)}
                eligible.append(j)
        domains[i]=eligible
    need(total==167076 and before==70724 and sha(U)==base['native_upper_sha256'],'Initial canonical native universe')
    for i in a.supports:
        summary=read(a.archives/f'native-support{i}-pencil-complete.json');old_count=before;ids=[];starts=[];steps=0;reasons=Counter();previous_end=0
        for interval in summary['receipts']:
            lo,hi=interval['start'],interval['end'];record=read(a.archives/f'native-support{i}-pencil-{lo:04d}-{hi:04d}.json'); need(lo==previous_end and record['support']==i and record['ids']==domains[i][lo:hi] and len(record['tested'])==hi-lo,'Changed range or missing hosts');previous_end=hi
            for hit in record['hits']:
                j=hit['id'];need(j in record['ids'] and j not in ids and hit['checked_pencils']>=1,'Wrong or duplicated signed host');m=hosts[i,j];method=check(flags,C,m,linear)(hit['rejection']);reasons[method]+=1;ids.append(j);steps+=len(hit['rejection'].get('steps',[]))
        need(previous_end==len(domains[i]) and sorted(ids)==sorted(summary['excluded_signed_row_ids']) and dict(reasons)==summary['methods'],'Wrong signed branch set')
        fresh=[]
        for j in ids:
            for d,t in hosts[i,j]['cells']:
                k=d*N+t;times[k]-=1
                if times[k]==0:
                    need(U[k//8]&(1<<(k%8)),'Missing old possible cell');U[k//8]^=1<<(k%8);fresh.append((d,t))
        reported=sorted(tuple(x)for x in summary['lost_native_possible_cells']);need(sorted(fresh)==reported and sha(U)==summary['native_possible_sha256'],'New signed-native projection');before-=len(ids)
        needed=set(fresh);incidence=set();negative_mask=bytearray(len(U));add,neg,rep=linear['add'],linear['negative'],linear['rep']
        for d,t in needed:
            if not t:continue
            arms={d,rep[add(d,t)],rep[add(d,neg[t])]};line=arms|{rep[t]};need(len(arms)==3 and all((x,t)in needed for x in arms),'Incomplete signed orbit');need(any(line&native_line for _,_,native_line in original),'Missing compulsory nonshort intersection');incidence.add((min(arms),t));k=d*N+t;m=1<<(k%8);need(not(absolute[k//8]&m),'Redundant absolute exclusion');absolute[k//8]|=m;negative_mask[k//8]|=m
        need(count(negative_mask)==3*len(incidence) and bytes(negative_mask)==zlib.decompress(b64decode(summary['bitmask_zlib_base64'])),'New global delta');need(sha(absolute)==summary['absolute_signed_sha256'] and before==summary['remaining_native_rows'],'Absolute union or row count');need(steps==summary.get('physical_steps',summary.get('physical_proof_steps')),'Explicit trace steps')
        out={'support':i,'input_rows':previous_end,'excluded':len(ids),'geometric_steps':steps,'modes':dict(reasons),'new_global_cells':count(negative_mask),'total_global_cells':count(absolute),'total_native_rows':before,'native_possible_sha256':sha(U),'absolute_signed_sha256':sha(absolute)};outcomes.append(out);print(json.dumps(out),flush=True)
    return {'supports':outcomes,'all_traced_physical_steps':sum(r['geometric_steps']for r in outcomes),'total_excluded_hosts':sum(r['excluded']for r in outcomes),'absolute_signed_cells':count(absolute),'absolute_signed_sha256':sha(absolute),'remaining_native_host_rows':before,'native_possible_cells':count(U),'native_possible_sha256':sha(U)}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('geometry','check-traces','baseline','absolute','flags','archives','output'):p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('supports',nargs='+',type=int);a=p.parse_args();result=main(a);a.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items()if k!='supports'}))
