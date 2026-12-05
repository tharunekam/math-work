"""Independently verify single and pair coverage by unions of geometric rectangles.

Each rectangle comes from an explicit induced forbidden-colouring embedding.
Its profile-coordinate restrictions follow directly from the checked edges.
Bitsets are used only to verify coverage of all remaining assignments.
"""
import argparse,hashlib,json,lzma,struct
from collections import Counter
from itertools import groupby
from pathlib import Path
from check_witnesses import read_models

folder=Path(__file__).resolve().parent
models=read_models(folder/'models.tsv')
selected={int(row['id']) for row in json.loads((folder/'reduced-obstructions-256.json').read_text())}
all_roots=[i for i,m in enumerate(models) if m[0]==6 and i not in selected]

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b

def columns(rows):
    result=[[0]*4 for _ in range(6)]
    for j,row in enumerate(rows):
        for i in range(6):result[i][row>>(2*i)&3]|=1<<j
    return result

def rectangle(root,stage,word,cols,universe):
    ident=word&65535
    if ident not in selected:raise ValueError('unapproved obstruction')
    size,kind,edges,_=models[ident];site=[word>>(16+4*i)&15 for i in range(size)];color=[word>>(52+2*i)&3 for i in range(4)]
    if len(set(site))!=size or max(site)>=6+stage or set(range(6,6+stage))-set(site) or sorted(color)!=[0,1,2,3]:raise ValueError('invalid site or colour injection')
    base=models[root][3];mask=[universe]*stage;cross=-1
    for (i,j),c in edges:
        a,b=site[i],site[j]
        if a>b:a,b=b,a
        v=color[c]
        if b<6:
            if base[a][b]!=v:raise ValueError('wrong inherited edge label')
        elif a<6:mask[b-6]&=cols[a][v]
        else:cross=v
    if stage==2 and cross<0:raise ValueError('missing mutual edge')
    return tuple(mask)+(cross,)

def table_groups(table):
    with table.open() as f:
        for root,ls in groupby(f,key=lambda l:int(l.split()[1])):
            singles=set();pairs=[]
            for line in ls:
                tag,_,*xs=line.split();v=tuple(map(int,xs))
                if tag=='S':singles.add(v[0])
                elif tag=='P':pairs.append(v)
                else:raise ValueError('unknown table tag')
            yield root,sorted(singles),pairs

def open_binary(path,mode):return lzma.open(path,mode,preset=2) if mode=='wb' and path.suffix=='.xz' else lzma.open(path,mode) if path.suffix=='.xz' else path.open(mode)

def run(a):
   groups=iter(table_groups(a.table));current=next(groups,None);fullcols=columns(range(4096));full=(1<<4096)-1;counts=Counter()
   output=open_binary(a.compact,'wb') if a.compact else None
   with open_binary(a.words,'rb') as data:
    last = a.start + a.limit if a.limit else len(all_roots)
    for index,root in enumerate(all_roots[:last]):
      if current and current[0]==root:
          _,single,pairs=current;current=next(groups,None)
      else:single=[];pairs=[]
      if index<a.start:
          for stage in (1,2):
              raw=data.read(24)
              if len(raw)!=24:raise ValueError('truncated skip header')
              r,t,num=struct.unpack('<QQQ',raw)
              if (r,t)!=(root,stage) or len(data.read(8*num))!=8*num:raise ValueError('invalid skipped group')
          continue
      rowno={v:i for i,v in enumerate(single)};domain=(1<<len(single))-1;smallcols=columns(single)
      accepted=[[0]*len(single) for _ in range(4)]
      for x,y,c in pairs:accepted[c][rowno[x]]|=1<<rowno[y]
      positives=sum(1<<x for x in single)
      for stage in (1,2):
        head=data.read(24)
        if len(head)!=24:raise ValueError(f'missing root {root} stage {stage}')
        rid,tag,num=struct.unpack('<QQQ',head)
        if (rid,tag)!=(root,stage):raise ValueError('wrong parent/stage order')
        content=data.read(8*num)
        if len(content)!=8*num:raise ValueError('truncated witness list')
        by_support={}
        for (word,) in struct.iter_unpack('<Q',content):
            support=rectangle(root,stage,word,fullcols if stage==1 else smallcols,full if stage==1 else domain)
            by_support.setdefault(support,word)
        required=[]
        if stage==1:
            covered=0
            for (s,_),w in sorted(by_support.items(),key=lambda x:-x[0][0].bit_count()):
                if s&positives:raise ValueError('obstruction intersects retained single')
                if s&~covered:covered|=s;required.append(w)
            if (covered|positives)!=full:raise ValueError('uncovered single')
            counts['single_assignments']+=4096;counts['allowed_single']+=len(single)
        else:
            covered=[[0]*len(single) for _ in range(4)]
            for (left,right,c),w in sorted(by_support.items(),key=lambda x:-x[0][0].bit_count()*x[0][1].bit_count()):
                active=list(bits(left));row=covered[c]
                if any(right&accepted[c][j] for j in active):raise ValueError('obstruction intersects compatible pair')
                if any(right&~row[j] for j in active):
                    required.append(w)
                    for j in active:row[j]|=right
            for c in range(4):
                for j in range(len(single)):
                    if (covered[c][j]|accepted[c][j])!=domain:raise ValueError('uncovered pair')
            counts['pair_assignments']+=4*len(single)**2;counts['allowed_pair']+=len(pairs)
        counts[f'stage{stage}_words']+=num
        counts[f'stage{stage}_support']+=len(by_support)
        counts[f'stage{stage}_selected']+=len(required)
        if output:
            output.write(struct.pack('<QQQ',root,stage,len(required)))
            output.write(struct.pack('<'+'Q'*len(required),*required))
      counts['roots']+=1
      if counts['roots']%250==0:print('checked',counts['roots'],'roots',flush=True)
    if last>=len(all_roots) and data.read(1):raise ValueError('unexpected extra root')
   if output:output.close()
   print(dict(counts),flush=True)
   print('input sha256',hashlib.sha256(a.words.read_bytes()).hexdigest(),flush=True)
   if a.report:a.report.write_text(json.dumps(dict(counts),indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('table',type=Path);p.add_argument('words',type=Path);p.add_argument('--compact',type=Path);p.add_argument('--start',type=int,default=0);p.add_argument('--limit',type=int,default=0);p.add_argument('--report',type=Path);run(p.parse_args())
