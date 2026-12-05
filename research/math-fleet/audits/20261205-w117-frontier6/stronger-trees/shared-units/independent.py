"""Check every shared unit against the literal DIMACS file and reconstruct the exact original postfix proof."""
import hashlib,json,struct,sys
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
args=sys.argv[1:];formula=R/'input/inputs/formula.cnf'
if args[:1]==['--formula']:
 formula=Path(args[1]);args=args[2:]
raw=formula.read_bytes();assert sha(raw)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in raw.splitlines()[1:]];codes=[]
for m,offset in [(2,0),(16,38642)]:
 for j in range(277//m):codes.extend(offset+278*j+a for a in range(278-m*(j+1)))
codes.extend(range(43646,43788));assert len(codes)==len(rows);lookup=dict(zip(codes,rows))
for f in args:
 folder=Path(f);s=json.loads((folder/'selection.json').read_bytes());blob=(folder/'tree.json').read_bytes();assert sha(blob)==s['tree_sha256'];tree=json.loads(blob)
 if 'native_proof' in s:
  import gzip
  parent=folder.parent
  anchor_name=s.get('anchor_file','repair-summary.json')
  assert anchor_name in {'origin.json','repair-summary.json'}
  anchor=json.loads((parent/anchor_name).read_bytes());native=gzip.decompress((parent/'verified.ptree.gz').read_bytes())
  assert anchor['verified_original']['verified'] and sha(native)==anchor['raw_sha256']==s['native_proof']
  source={'guard':anchor['guard'],'original_tree_sha256':sha(native)}
 else:
  original=R/'strengthened'/('rTTTTT-delete--275' if folder.name=='F6Strength16' else 'rFTTTT-delete--274/complement-15')
  source=json.loads((original/'hinted-independent.json').read_bytes())
 assert source['guard']==s['guard']
 stats=dict(original_rows=0,interior_units=0,terminal_units=0,source_contradictions=0,forks=0,literal_contradictions=0);recovered=[]
 def step(words,known,terminal):
  known=set(known)
  for i,w in enumerate(words):
   c=lookup[w&65535];available=[v for v in c if -v not in known];stats['original_rows']+=1
   if terminal and i==len(words)-1:assert not available
   else:
    assert len(available)==1;v=available[0];assert abs(v)-1==w>>16 and v not in known and -v not in known;known.add(v)
    stats['terminal_units' if terminal else 'interior_units']+=1
  return known
 def walk(t,g):
  if t[0]=='l':assert len(t)==2 and len(t[1])>0;step(t[1],g,True);stats['source_contradictions']+=1;recovered.append(0)
  elif t[0]=='x':assert t[1]+1 in g and -t[1]-1 in g;stats['literal_contradictions']+=1;recovered.append(0)
  else:
   assert len(t)==5 and t[0]=='b';v=t[1]+1;assert 1<=v<=278;g=step(t[2],g,False)
   walk(t[3],g|{v});walk(t[4],g|{-v});stats['forks']+=1;recovered.append(v)
 walk(tree,set(s['guard']));rsha=sha(b''.join(struct.pack('<H',x) for x in recovered));assert rsha==source['original_tree_sha256'] and stats['original_rows']==s['best_row_visits']
 out=dict(verified=True,original_dimacs_sha256=sha(raw),exact_postfix_sha256=rsha,shared_tape_sha256=sha(blob),signed_guard=s['guard'],previous_row_visits=s['original_row_visits'],**stats)
 (folder/'independent.json').write_text(json.dumps(out,indent=2)+'\n');print(folder.name,stats,'exact original topology',rsha,flush=True)
