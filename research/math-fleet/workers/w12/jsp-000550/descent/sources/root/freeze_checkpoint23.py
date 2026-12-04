from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';T=B/'checkpoint23-tasks.json';tasks={}
s='search2/ratio2-explicit-gaudron';h='search2/ratio2-height-constants';l='search2/ratio2-arch-lll';a='root/arch-height';p='c/ratio2-real-periods';k='general/ratio2/nonmatching/selmer-chabauty';g='general/ratio2/nonmatching/gaudron-review'
def task(n,d,out,cmd,man=[],extra=[]):
 tasks[n]=dict(cwd=d,target=out,command=cmd,manifests=[[d+'/'+x,d] for x in man],extra=extra)
for n,out,sc in [('kummer-duplication','verified.json','verify_dup.py'),('interpolation-rank','dup_bound.json','dup_bound.py')]:
 task(n,s,out,['@PYTHON',sc],['GAUDRON_SHA256SUMS'])
for n,d,sc,o,ma in [('algebraic-pole',s,'pole.gp','pole.txt','GAUDRON_SHA256SUMS'),('rational-duplication',s,'dup_samples.gp','dup_samples.txt','GAUDRON_SHA256SUMS'),('rational-gram-samples',h,'height_bits.gp','height_bits.txt','HEIGHT_SHA256SUMS')]:
 task(n,d,o,['@GP','-fq','-s','400M','../../general/ratio2/twist4-certificate/even.gp',sc],[ma])
task('height-gram',h,'gram.json',['@PYTHON','gram.py'],['HEIGHT_SHA256SUMS'])
task('trace-mod127',g,'trace.txt',['@GP','-fq','trace.gp'],['MANIFEST.sha256'])
task('conditional-two',k,'receipt.txt',['@PYTHON','replay.py','--gp','@GP'],['MANIFEST.sha256'],['general/ratio2/'+x for x in ['classes.gp','pair.gp','matching-descent/dyadic_witnesses.gp','field36-work/halves.txt']]+['search2/ratio2-steinberg-arithmetic/selmer-local/elliptic_places.jsonl'])
task('bounded-lattice',l,'small.json',['@PYTHON','lattice.py','../../c/ratio2-real-periods/periods512.json','--bits','384','--coefficient-digits','25','--transform','small_transform.json'],['SMALL_SHA256SUMS'])
task('numeric-cutoff',a,'cutoff.json',['@PYTHON','cutoff.py'],[],[a+'/'+x for x in ['cutoff.py','cutoff.json','NUMERIC_ENDPOINT.md']])
for digits in (64,512):
 task('certified-periods-'+str(digits),p,'periods'+str(digits)+'.json',['@PYTHON','integrate.py','--digits',str(digits)],[],[p+'/'+x for x in ['integrate.py','periods64.json','periods512.json','bounds.py']])
task('interval-metric',p,'bounds.json',['@PYTHON','bounds.py'],[],[p+'/'+x for x in ['integrate.py','periods64.json','periods512.json','bounds.py']])

j='search2/ratio2-projective-heights'
task('bezout-height',j,'bound.json',['@PYTHON','macaulay.py','--gp','@GP'],['PROJECTIVE_SHA256SUMS'])
task('gram128',j,'gram128.json',['@PYTHON','gram128.py'],['PROJECTIVE_SHA256SUMS'])
task('rational-128-samples',j,'bits128.txt',['@GP','-fq','-s','400M','../../general/ratio2/twist4-certificate/even.gp','height128.gp'],['PROJECTIVE_SHA256SUMS'])
task('arch-height-chain',l,'chain.json',['@PYTHON','chain.py'],['ARCH_SHA256SUMS'])
task('high-intervals',p,'high-verification.json',['@PYTHON','verify_high.py'],['HIGH_SHA256SUMS','PERIOD_SHA256SUMS'])
task('integrals-8500',a,'precise.json',['@PYTHON','replay_precise.py'],[],[a+'/precise.json',a+'/replay_precise.py']+[p+'/'+x for x in ['taylor.cpp','fast_integrate.py','integrate.py','periods8500.json']])
task('continued-fraction-classification',a,'classify.json',['@PYTHON','classify.py'],[],[a+'/'+x for x in ['classify.py','classify.json']])
task('farey-classification',a,'farey-two.json',['@PYTHON','farey.py','1','2','47'],[],[a+'/'+x for x in ['farey.py','farey-two.json']])
T.write_text(json.dumps(tasks,indent=2)+'\n')
