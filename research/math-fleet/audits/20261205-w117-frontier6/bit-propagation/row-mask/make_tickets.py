"""Read the hash-verified numeric proof and encode each row in one Unicode scalar."""
import dataclasses,hashlib,json,re,sys
from pathlib import Path
D=Path(__file__).resolve().parent
@dataclasses.dataclass(frozen=True)
class Node:
 key:int|None
 rows:tuple
 yes:object=None
 no:object=None
 @property
 def count(self):return len(self.rows) if self.key is None else self.yes.count+self.no.count
 @property
 def leaves(self):return 1 if self.key is None else self.yes.leaves+self.no.leaves
 def render(self):
  if self.key is None:return '(.leaf "'+''.join(chr(65536+i) for i in self.rows)+'")'
  return f'(.split {self.key} '+self.yes.render()+' '+self.no.render()+')'
def read(s):
 raw=re.search(r'^private def certificate : Certificate := (.*)$',s,re.M)[1]
 tokens=re.findall(r'\.split|\.leaf|[(),\[\]]|\d+',raw)
 assert ''.join(tokens)==re.sub(r'\s','',raw)
 seq=iter(tokens)
 def expect(s):assert next(seq)==s
 def parse():
  expect('(');typ=next(seq)
  if typ=='.split':
   key=int(next(seq)); n=Node(key,(),parse(),parse())
  else:
   assert typ=='.leaf';expect('[');items=[]
   while True:
    items.append(int(next(seq)));sep=next(seq)
    if sep==']':break
    assert sep==','
   n=Node(None,tuple(items))
  expect(')');return n
 ret=parse();assert next(seq,None) is None;return ret
path=Path(sys.argv[1]).resolve()
case=sys.argv[2];max_rows=int(sys.argv[3]); selected=sys.argv[4] if len(sys.argv)>4 else ''
assert case in ('rTTTTT','rFTTTT')
s=path.read_text()
assert hashlib.sha256(path.read_bytes()).hexdigest()=={'rTTTTT':'57b2a566f402a2c61848e9bbda8505a573a6d66e34cf73af08ab69ca81046e88','rFTTTT':'b05608a966a6fd4720eb25eb666eff4136ad8f7d2d48b3af57224a446a2be8df'}[case]
t=read(s); guard=re.search(r'^def guard(?:17)? : List Lit := (.*)$',s,re.M)[1]
nodes={};cuts=[]
def visit(n,path='',known='guard'):
 nodes[path]=(n,known)
 if n.count<=max_rows or n.key is None:
  cuts.append(path);return
 for ch,v,side in [('y','true',n.yes),('n','false',n.no)]:
  visit(side,path+ch,f'(({n.key},{v}) :: {known})')
visit(t); assert sum(nodes[p][0].count for p in cuts)==t.count
selected_index=int(selected) if selected.isdigit() else None
if selected_index is not None:assert selected_index<len(cuts)
header='import F6MaskedRows\nnamespace Green17FastPropagation.F6.Masked.'+case+'\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
body=[header,'def guard : List Lit := '+guard+'\n']
if selected_index is None:chosen=cuts
else:chosen=[cuts[selected_index]]
def name(p):return 'exclude_'+(p or 'root')
for p in chosen:
 n,g=nodes[p];nname=name(p)
 body.append('private def tape_'+nname+' : Tape := '+n.render()+'\n')
 body.append('theorem '+nname+' : Excluded '+g+' :=\n  exclude_tape _ tape_'+nname+' (by decide +kernel)\n')
if selected_index is None:
 for p in sorted((p for p in nodes if p not in cuts),key=len,reverse=True):
  n,g=nodes[p];body.append('theorem '+name(p)+' : Excluded '+g+' :=\n  fork _ '+str(n.key)+' '+name(p+'y')+' '+name(p+'n')+'\n')
 body.append('#print axioms '+name(''))
else:body.append('#print axioms '+name(chosen[0]))
body+=['end Green17FastPropagation.F6.Masked.'+case+'\n']
module='F6Tape'+case[1:]+('' if selected_index is None else f'Cut{selected_index}')
o=D/(module+'.lean');o.write_text('\n'.join(body))
print(json.dumps(dict(module=module,complete=selected_index is None,input_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),groups=len(cuts),represented=len(chosen),rows=sum(nodes[p][0].count for p in chosen),leaves=sum(nodes[p][0].leaves for p in chosen),bytes=o.stat().st_size,source_sha256=hashlib.sha256(o.read_bytes()).hexdigest(),partition=[(k,nodes[k][0].count,nodes[k][0].leaves) for k in cuts]),indent=2))
