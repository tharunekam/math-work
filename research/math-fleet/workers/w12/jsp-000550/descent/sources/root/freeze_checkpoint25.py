from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';S='search2/ratio4-6-12-arch';P='c/remaining-real-periods';G='general/ratio6_12-arch-shared';F='root/five-final';E='root/arch-height';X='root/next-ratios';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
common=[str(v.relative_to(R)) for v in (R/G).glob('*') if v.is_file()]+[X+'/'+v for v in ['basis6.m','basis12.m','magma6.txt','magma12-timeout.txt','magma-height12.txt','bases.py','basis6.json']]+['general/ratio2/twist4-certificate/even.gp','general/ratio32-arch/duplication.py']
for i in (4,6,12):
 k=str(i);s=f'general/ratio{k}-arch'; digits=18000 if i==4 else 23000
 put('arithmetic-'+k,s,'replay.txt',['@PYTHON','replay.py','--gp','@GP'] if i==4 else ['@PYTHON','../ratio6_12-arch-shared/replay.py',k,'--gp','@GP'],['MANIFEST.sha256'] if (R/s/'MANIFEST.sha256').exists() else [],common+[str(v.relative_to(R)) for v in (R/s).glob('*') if v.is_file()])
 put('lattice-'+k,S,'r'+k+'/verified.json',['@PYTHON','replay_case.py','--ratio',k] if i==4 else ['@PYTHON','replay_rank6.py','--ratio',k,'--gp','@GP'],['R'+k+'_SHA256SUMS'])
 put('analytic-'+k,P,'r'+k+'/bounds.json',['@PYTHON','bounds.py',k],['MANIFEST.sha256','SHARED_SHA256SUMS'])
 put('high-nesting-'+k,P,'r'+k+'/high-verification.json',['@PYTHON','verify_high.py',k],['MANIFEST.sha256'])
 put('gauss-'+k,P,'r'+k+'/periods512.json',['@PYTHON','integrate.py',k,'--digits','512'],['MANIFEST.sha256'])
 put('integrals-'+k,F,'precise'+k+'.json',['@PYTHON','replay_precise.py',k],[],[F+'/replay_precise.py',F+'/precise'+k+'.json',P+'/fast_integrate.py',P+'/r'+k+'/periods'+str(digits)+'.json','c/ratio2-real-periods/fast_integrate.py','c/ratio2-real-periods/taylor.cpp'])
 power=105 if i==12 else 28;o=f'farey-{k}-{power}.json'
 put('all-scales-'+k,E,o,['@PYTHON','farey.py','1',k,str(power)],[],[E+'/farey.py',E+'/'+o])
put('full-six-basis',X,'basis6.json',['@PYTHON','bases.py','6'],[],common)
(B/'checkpoint25-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
