"""Check translated plane classes for each directly open isolated signed-line choice."""
from collections import Counter
import ctypes,json
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;sp=spec_from_file_location('g',H/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
from short_census import CHECKER_SHA256
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--checker',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 assert sha256(a.checker.read_bytes()).hexdigest()==CHECKER_SHA256
 D=g.relations.geometry(g.load(H/'direct-census.json')['sample_record'])
 ns=set(g.load(H/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
 source=g.load(H/'conditional-lines-direct.json');lib=ctypes.CDLL(str(a.checker.resolve()))
 P=ctypes.POINTER;lib.one_short_pass.argtypes=[P(ctypes.c_short),P(ctypes.c_short),P(ctypes.c_int),P(ctypes.c_longlong)];lib.one_short_pass.restype=ctypes.c_int
 records=[]
 for case in source['records']:
  if case['direct_status']:continue
  d,t=case['tested_d'],case['total'];table=D|{u:t for u in case['six_signed_arms']}
  T=ctypes.c_short*2187;inbuf=T(*(table.get(i,-1)for i in range(2187)));records_round=[]
  for _ in range(1093):
   out=T();w=(ctypes.c_int*7)();stats=(ctypes.c_longlong*3)();status=lib.one_short_pass(inbuf,out,w,stats);row={'status':status,'stats':list(stats)};records_round.append(row)
   if status:
    row['witness']=list(w);outcome='class-checker-obstruction';break
   new=[r for r in range(1,2187) if r<g.neg[r] and out[r]!=inbuf[r]]
   assert all(inbuf[r]==-1 and out[r]==out[g.neg[r]]==0 for r in new)
   row['implied_shorts']=new;bad=set(new)&ns
   if bad:
    row['forbidden_shorts']=sorted(bad);outcome='forced-nonshort-conflict';break
   if not new:outcome='bounded-open';break
   inbuf=out
  else:raise ValueError('failed to reach finite fixed point')
  records.append({'d':d,'t':t,'outcome':outcome,'rounds':records_round});print(d,t,outcome,flush=True)
 a.output.write_text(json.dumps({'checker_sha256':CHECKER_SHA256,'case_count':len(records),'records':records},separators=(',',':'))+'\n')
if __name__=='__main__':main()
