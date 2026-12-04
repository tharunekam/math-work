from pathlib import Path
from ast import literal_eval
from subprocess import run
h=Path(__file__).resolve().parent
forms=[literal_eval(l[5:]) for l in (h/'perp_nine_global.log').read_text().splitlines() if l.startswith('FORM ') and l.endswith(']]')]
(h/'perp_nine_global_data.gp').write_text('Jf='+str(forms)+';\n')
s=(h/'perp_nine_local.gp').read_text().replace('perp_nine_local_data','perp_nine_global_data').replace('cc,V,Vec(opts)','cc,vector(3,i,Vec(V[,i])),Vec(opts)')
(h/'perp_nine_global_local.gp').write_text(s)
with (h/'perp_nine_global_local.log').open('w') as f,(h/'perp_nine_global_local.err').open('w') as e:run([str(h.parent.parent/'elliptic/runtime/usr/bin/gp'),'-q','-s','400000000','perp_nine_global_local.gp'],cwd=h,stdout=f,stderr=e)
records=[literal_eval(l[6:]) for l in (h/'perp_nine_global_local.log').read_text().splitlines() if l.startswith('LOCAL')]
from collections import Counter
print('input',len(forms),'unobstructed',len(records),'split prime counts',Counter(len(z[-1]) for z in records))
