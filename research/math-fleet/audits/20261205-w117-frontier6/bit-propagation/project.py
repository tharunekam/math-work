"""Project source-verified original conflict tickets to their ordered geometric rows."""
import hashlib,pathlib,re,json,collections,sys,gzip
from pathlib import Path
D=Path(__file__).resolve().parent; K=Path(sys.argv[1]) if len(sys.argv)>1 else D.parent/'kernel'
out=Path(sys.argv[2]) if len(sys.argv)>2 else D/'groups';out.mkdir(exist_ok=True,parents=True)
def sha(b):return hashlib.sha256(b).hexdigest()
binding=json.loads((K/'source-binding.json').read_text())
guard=binding['original_cube']
orig=re.compile(r'\.(guard \(\d+, (?:true|false)\)|(?:red|blue) \d+ \d+|pair \d+|end277|end276|witness)')
lits=re.compile(r'\((\d+), (true|false)\)')
def literal(p):x,b=p;return (int(x)+1)*(1 if b=='true' else -1)
def clause(o):
 p=o.split();k=p[0]
 if k in ('red','blue'):
  _,j,a=p;span=2 if k=='red' else 16
  return [(1+int(a)+i*(int(j)+1))*(-1 if k=='red' else 1) for i in range(span+1)]
 if k=='pair':
  d=int(p[1])+1;return [-(279-2*d),-(279-d)]
 if k=='end277':return [-278]
 if k=='end276':return [-277]
 if k=='witness':return list(range(262,277))
 raise ValueError(o)
def replay(rows,units):
 known=set(units);assert not (known & {-v for v in known})
 for i,r in enumerate(rows):
  remaining=[v for v in clause(r) if -v not in known]
  if not remaining:return i+1
  assert len(remaining)==1,(r,units,remaining)
  known.update(remaining)
 raise ValueError('unterminated')
summary={}
for j in range(35):
 name=f'F6Group{j:02}';fn=name+'.lean';src=(K/fn).read_bytes()
 assert binding['generated'][fn]==sha(src)
 source=src.decode();records={}
 for ix,ss in re.findall(r'private def rows(\d+) : List Origin := \[(.*)\]',source):
  items=orig.findall(ss);assert ', '.join('.'+x for x in items)==ss
  geometry=[x for x in items if not x.startswith('guard ')]
  source=source.replace('['+ss+']','['+', '.join('.'+x for x in geometry)+']',1)
  records[ix]={'before':len(items),'after':len(geometry),'geom':geometry}
 for ls,ix in re.findall(r'of_rows \(under \[(.*?)\]\) rows(\d+) \(by decide \+kernel\)',source):
  extra=[literal(x) for x in lits.findall(ls)]
  rr=records[ix];rr['early_stop']=replay(rr.pop('geom'),guard+extra)
 assert all('early_stop' in x for x in records.values())
 source=source.replace('import F6Case','import F6FastGeometric').replace('DPLL.Group','DPLL.FastGroup').replace('  of_rows ','  with_fast_rows ')
 final=(out/('Fast'+fn));final.write_text(source)
 summary[name]=dict(leaves=len(records),before=sum(x['before'] for x in records.values()),geometric_rows=sum(x['after'] for x in records.values()),until_first_conflict=sum(x['early_stop'] for x in records.values()),source_hash=sha(src),projected_hash=sha(final.read_bytes()))
assert sum(x['leaves'] for x in summary.values())==559 and sum(x['before'] for x in summary.values())==45583
totals={k:sum(x[k] for x in summary.values()) for k in ('leaves','before','geometric_rows','until_first_conflict')}
(out/'projection.json').write_text(json.dumps(dict(original_binding_sha256=sha((K/'source-binding.json').read_bytes()),totals=totals,groups=summary),indent=2)+'\n')
print(totals)
