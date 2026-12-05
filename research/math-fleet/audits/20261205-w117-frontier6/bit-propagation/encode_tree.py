"""Freeze the direct minimum-17 geometric contradictions into one bounded binary certificate."""
import json,re,pathlib,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
def code(tag):
 a=tag.split();k=a[0]
 if k in ['red','blue']:
  j,v=map(int,a[1:]);assert 0<=v<278
  return (0 if k=='red' else 38642)+278*j+v
 elif k=='pair':return 43646+int(a[1])
 else:return {'end277':43785,'end276':43786,'witness':43787}[k]
orig=re.compile(r'\.(red \d+ \d+|blue \d+ \d+|pair \d+|end277|end276|witness)')
nodes={}
for k in range(35):
 ns=f'FastGroup{k:02}';s=(D/f'FastF6Group{k:02}.lean').read_text()
 tickets={}
 for idx,raw in re.findall(r'private def rows(\d+) : List Row := \[(.*)\]',s):
  items=orig.findall(raw);assert ', '.join('.'+i for i in items)==raw
  tickets[idx]=[code(a) for a in items]
 for n,term in re.findall(r'(?:private )?theorem (p\d+|closed) : Excluded \(under \[.*?\]\) :=\s*\n\s*(.*)',s):
  if term.startswith('by_rows'):
   ix=re.search(r'\brows(\d+) ',term)[1];nodes[ns+'.'+n]=tickets[ix]
  else:
   m=re.search(r'\]\) (\d+) (\w+) (\w+)$',term);nodes[ns+'.'+n]=(int(m[1]),ns+'.'+m[2],ns+'.'+m[3])
s=(D/'F6FastClosed.lean').read_text()
for n,ss in re.findall(r'(?:private )?theorem (p\d+|closed) : Excluded \(under \[.*?\]\) :=\s*\n\s*(.*)',s):
 def qualify(h):return h if '.' in h else 'root.'+h
 m=re.search(r'\]\) (\d+) ([\w.]+) ([\w.]+)$',ss)
 nodes['root.'+n]=(int(m[1]),qualify(m[2]),qualify(m[3]))
seen=set();tc=0;bc=0
def emit(n):
 global tc,bc
 assert n not in seen;seen.add(n)
 a=nodes[n]
 if isinstance(a,list):
  tc+=1
  return '(.leaf ['+','.join(map(str,a))+'])'
 bc+=1
 v,x,y=a
 return f'(.split {v} '+emit(x)+' '+emit(y)+')'
obj=emit('root.closed');assert seen==set(nodes) and tc==559 and bc==558
g=re.search(r'def guard17 : List Lit := (.*)',(D/'F6MinimalCase.lean').read_text())[1]
t='''import F6DecisionTree

namespace Green17FastPropagation.F6.Compact
open Green17FastPropagation Green17FastPropagation.F6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def guard17 : List Lit := '''+g+'\nprivate def certificate : Certificate := '+obj+'''

theorem closed : Excluded guard17 :=
  exclude_certificate guard17 certificate (by decide +kernel)

#print axioms closed
end Green17FastPropagation.F6.Compact
'''
q=D/'F6CompactCase.lean';q.write_text(t);print(len(t.encode()),hashlib.sha256(t.encode()).hexdigest(),tc,bc)
