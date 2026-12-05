"""Check each of nine newly required signed orbits, first alone and then alongside the hypothesis that forces it."""
import argparse,ctypes,json,sys
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
from short_census import classify,CHECKER_SHA256
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--checker',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 g.check(sha256(a.checker.read_bytes()).hexdigest()==CHECKER_SHA256,'changed native oracle');lib=ctypes.CDLL(str(a.checker.resolve()))
 D=g.relations.geometry(g.load(H/'direct-census.json')['sample_record']);ns=set(g.load(H/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52};records=[]
 for e in g.load(H/'signed-cross-plane-implications.json')['evidence']:
  if e['outcome']!='forced':continue
  rel=e['shared_geometry'];single=[rel['arms'][0],rel['total']]
  for phase,orbits in [('new_line_only',[single]),('both_required',[e['initial_line'],single])]:
   A=dict(D)
   for d,t in orbits:
    for u in g.relations.differences([0,d,g.sub(t,d)]):g.check(A.setdefault(u,t)==t,'inconsistent chosen orbits')
   C=ctypes.c_short*2187;buf=C(*(A.get(i,-1) for i in range(2187)));wt=(ctypes.c_int*3)();status=lib.check_partial(buf,wt);res={'mode':phase,'initial_orbits':orbits,'direct_status':status}
   if status:
    proof=classify(A,wt,status);g.relations.noncollinear(proof['seed'],A);P=g.relations.add_joins(proof['seed'],proof['joins'],A);g.check(len(P)==proof['size'] and (status==1 and len(P)==28 or status==2 and 3<len(P)<27 and all(g.sub(x,y) in A and g.sub(A[g.sub(x,y)],g.add(x,y)) in P for x,y in combinations(P,2))),'bad direct certificate');res['physical_direct']=proof
   else:
    rounds=[]
    for _ in range(1093):
     updated=C();q=(ctypes.c_int*7)();stats=(ctypes.c_longlong*3)();code=lib.one_short_pass(buf,updated,q,stats);r={'status':code,'statistics':list(stats)};rounds.append(r)
     if code:r['witness']=list(q);break
     fresh=[v for v in range(1,2187) if v<g.neg[v] and updated[v]!=buf[v]]
     g.check(all(buf[v]==-1 and updated[v]==updated[g.neg[v]]==0 for v in fresh),'unsupported signed output')
     r['new_shorts']=fresh;conflict=sorted(ns.intersection(fresh))
     if conflict:r['forced_nonshort']=conflict;break
     if not fresh:break
     buf=updated
    res['translated_rounds']=rounds
   records.append(res);print(orbits,status,res.get('translated_rounds',[{}])[-1].get('status'),flush=True)
 a.output.write_text(json.dumps({'sample':323,'checker_sha256':CHECKER_SHA256,'only_initial_signed_line_orbits_are_assumed':True,'records':records},separators=(',',':'))+'\n')
if __name__=='__main__':main()
