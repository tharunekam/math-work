"""Run the variable-width, free-sink frontier and independently verify every result."""
import argparse,json,subprocess
from search_cap import HERE,verify
from validate import validate
p=argparse.ArgumentParser();p.add_argument('--r',nargs='+',type=int,required=True);p.add_argument('--k',type=int,default=5);p.add_argument('--seconds',type=int,default=22);p.add_argument('--states',type=int,default=1300000);p.add_argument('--mode',type=int,default=0);p.add_argument('--seed',type=int,default=1);p.add_argument('--window',type=int,default=20);p.add_argument('--oddk',type=int,default=20);p.add_argument('--log',default='mobile-free.jsonl');p.add_argument('--wide',action='store_true');p.add_argument('--oddfile');p.add_argument('--odd-bound',type=int);p.add_argument('--exe');a=p.parse_args()
even=json.load(open(HERE.parent/'template'/'full_r30.json'));odd=json.load(open(a.oddfile or HERE/'fullodd63.json'))
if a.odd_bound:
 from upper_obstruction import enumerate_patterns
 odd=enumerate_patterns(list(range(1,a.odd_bound+1,2)))[1]
for r in a.r:
 for par in ([0] if a.mode==4 else [0,1]):
  e=[t for t in even if abs(t[-1])<=r and len(t)<=a.k];o=[t for t in odd if len(t)<=a.oddk]
  rows=[[len(e)+len(o),a.seconds,a.states,a.seed,par,a.mode,a.window],*[[len(t),*t] for t in e],*[[-len(t),*t] for t in o]]
  inp='\n'.join(' '.join(map(str,row)) for row in rows)+'\n'
  z=subprocess.run([str(HERE/(a.exe or ('mobile-wide-acyclic' if a.mode==8 and a.wide else 'mobile-wide-patch' if a.mode>=7 and a.wide else 'mobile-wide' if a.wide else 'mobile-frontier')))],input=inp,text=True,capture_output=True,check=True);lines=z.stdout.splitlines();h=lines[0].split();row={'r':r,'even_max_terms':a.k,'odd_max_terms':a.oddk,'oddfile':a.oddfile,'odd_bound':a.odd_bound,'wide':a.wide,'seed':a.seed,'par':par,'mode':a.mode,'result':lines[0]}
  if h[0]=='SAT':
   C,sink=map(int,h[1:]);es=[tuple(map(int,l.split())) for l in lines[1:]];verify(C,es,sink);report=validate(C,es,sink=sink);(HERE/f'mobile-candidate-{C}.json').write_text(json.dumps({'C':C,'sink':sink,'edges':es,'verification':report},indent=2)+'\n')
  s=json.dumps(row);print(s,flush=True)
  with open(HERE/a.log,'a') as out:print(s,file=out)
