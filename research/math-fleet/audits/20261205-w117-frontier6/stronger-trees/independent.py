"""Check the shipped theorem guards, join edges, all packed unit witnesses, and original binary topology."""
import gzip,hashlib,json,re,struct,sys
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
args=sys.argv[1:]
formula=R/'input/inputs/formula.cnf'
if args[:1]==['--formula']:
 formula=Path(args[1]);args=args[2:]
for data in args:
 p=Path(data);s=p.read_text();d=p.parent;receipt=json.loads((d/'receipt.json').read_bytes());raw=gzip.decompress((d/'proof.ptree.gz').read_bytes())
 assert sha(raw)==receipt['proof_raw_sha256'] and not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
 cnf=formula.read_bytes();assert sha(cnf)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
 rows=[tuple(map(int,l.split()[:-1])) for l in cnf.splitlines()[1:]];codes=[]
 for span,offset in [(2,0),(16,38642)]:
  for delta in range(1,277//span+1):
   codes.extend(offset+278*(delta-1)+a for a in range(278-span*delta))
 codes.extend(range(43646,43788));assert len(codes)==len(rows)==21602;source=dict(zip(codes,rows))
 def lits(t):return [(int(a)+1)*(1 if b=='true' else -1) for a,b in re.findall(r'\((\d+), *(true|false)\)',t)]
 g=lits(re.search(r'^def guard : List Lit := (.*)$',s,re.M)[1]);assert g==receipt['guard']
 proofs={tag:(lits(typ),expr.strip()) for tag,typ,expr in re.findall(r'^theorem closed_([a-z]+) : Excluded (.*) :=\n  ([^\n]+)',s,re.M)}
 tickets=dict(re.findall(r'^private def tape_closed_([yn]+) : Tree := (.*)$',s,re.M))
 totals=dict(rows=0,leaves=0,splits=0,groups=0,external_joins=0,max_rows=0)
 handled=set();reconstructed=[]
 def visit(tag,path):
  key=tag or 'root';expected=tuple(reversed(path))
  given,expr=proofs[key];assert tuple(given)==expected;handled.add(key)
  if key in tickets:
   assert expr=='exclude_tree _ tape_closed_'+key+' (by decide +kernel)';totals['groups']+=1
   text=tickets[key];tokens=re.findall(r'\.split|\.leaf|\(|\)|\d+',text);assert ''.join(tokens)==''.join(text.split());it=iter(tokens)
   def parse(q):
    assert next(it)=='(';k=next(it)
    if k=='.split':
     v=int(next(it))+1;assert 0<v<=278 and all(abs(x)!=v for x in g+list(q));parse(q+(v,));parse(q+(-v,));reconstructed.append(v);totals['splits']+=1
    else:
     assert k=='.leaf';length=int(next(it));tape=int(next(it));assert length>0;known=set(g)|set(q)
     for i in range(length):
      word=tape&((1<<25)-1);tape>>=25;clause=source[word&65535];claim=1+(word>>16)
      available=[l for l in clause if -l not in known]
      if i==length-1:assert len(available)==0
      else:assert len(available)==1 and abs(available[0])==claim;known.add(available[0])
     assert tape==0;reconstructed.append(0);totals['rows']+=length;totals['leaves']+=1;totals['max_rows']=max(totals['max_rows'],length)
    assert next(it)==')'
   parse(path);assert next(it,None) is None
  else:
   one=re.fullmatch(r'fork _ ([0-9]+) closed_([yn]+) closed_([yn]+)',expr);assert one
   v=int(one[1])+1;assert one.groups()[1:]==(tag+'y',tag+'n') and 0<v<=278
   visit(tag+'y',path+(v,));visit(tag+'n',path+(-v,));totals['splits']+=1;totals['external_joins']+=1;reconstructed.append(v)
 visit('',());assert handled==set(proofs)
 assert b''.join(struct.pack('<H',i) for i in reconstructed)==raw
 result=dict(verified=True,source_sha256=sha(p.read_bytes()),formula_sha256=sha(cnf),original_tree_sha256=sha(raw),guard=g,**totals)
 (d/'hinted-independent.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
