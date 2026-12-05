import base64,json,runpy,sys
from pathlib import Path
p=Path(__file__).parent
lib=runpy.run_path(str(p/'verify-native-equivalences.py'));data=json.loads((p/'native-short-equivalences-and-1996.json').read_text());C=data['coordinate_catalogue'];occupied,native=lib['initial'](C);skip={(q['i'],q['id']) for q in data['exclusions_from_cap']}|{(21,792)}
for arg in sys.argv[1:]:
 i=int(arg);s,A,L=native[i];m=base64.b64decode(data['previous_rows_by_support'][i]['survivor_bitmap']);models=[]
 for j,(short,cells)in enumerate(lib['placements'](s,A,L,occupied),1):
  if (m[(j-1)//8]>>((j-1)%8))&1 and (i,j)not in skip:models.append({'id':j,'support':i,'space':sorted(d for d,t in cells),'short':sorted(short),'cells':sorted(cells)})
 (p/f'support-{i}-input.json').write_text(json.dumps({'catalogue':C,'models':models},separators=(',',':')));print(i,len(models))
