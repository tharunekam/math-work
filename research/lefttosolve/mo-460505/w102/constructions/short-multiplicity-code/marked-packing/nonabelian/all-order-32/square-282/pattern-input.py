import json,sys
from pathlib import Path
def assemble(path,done):
 c=json.loads(Path(path).read_text());ps=[p for i,p in enumerate(c['patterns'])if i not in done];U=sorted(set().union(*(set(map(tuple,p['family']))for p in ps)));IDS={e:i for i,e in enumerate(U)}
 sat=sorted(set.intersection(*(set(p['always_external'])for p in ps)));req=sorted(set.intersection(*(set(p['full_match'])for p in ps)))
 assert len(U)<=192
 return [c['source_board'],*c['marks'],*(v for q in c['planes']for v in q),len(U),*(v for e in U for v in e),len(sat),*sat,len(req),*req,len(ps),*(v for p in ps for v in (len(p['family']),*[IDS[tuple(e)]for e in p['family']]))]
if __name__=='__main__':
 n=int(sys.argv[1]);file=Path('exterior-strong-'+str(n)+'.log')
 done=set()if not file.exists()else {int(s.split()[0]) for s in file.read_text().splitlines()if s.endswith('found 0')}
 print(*assemble('exterior-section-'+str(n)+'.json',done))
