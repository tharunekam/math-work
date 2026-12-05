"""Move small same-shape table blocks into kernel-native Nat bit operations."""
from math import log2
from pathlib import Path
import argparse, re, json

def balance(items,key='q'):
    if len(items)==1: return items[0][1]
    m=len(items)//2
    return f'(if {key} < {items[m][0]} then {balance(items[:m],key)} else {balance(items[m:],key)})'

def encode(g,limit):
    lens=[max(1,v.bit_length()) for v in g]; w=max(lens); os=[0]
    for n in lens:os.append(os[-1]+n)
    stride=max(1,os[-1].bit_length());cap=1<<stride
    if w*len(g)-sum(lens) < (len(g)+1)*stride:
        code=w; start=[w*i for i in range(len(g))];sizes=[w]*len(g)
    else:
        assert os[-1]<65536
        code=65536+stride+(sum(v<<(stride*i) for i,v in enumerate(os))<<5);start=os[:-1];sizes=lens
    word=sum(v<<off for v,off in zip(g,start));
    for i,v in enumerate(g):
        if code<65536: shift=code*i;width=code
        else:
            meta=code-65536;stride=meta%32;mark=meta>>(5+stride*i);shift=mark%cap;width=((mark>>stride)%cap)-shift
        assert ((word>>shift) & ((1<<width)-1))==v
    return code,word

def pack_table(s,prefix,group=16,pg=16):
    pat=re.compile(r'^def '+prefix+r'\d+ : Array Nat := #\[([^\]]*)\]\n',re.M)
    values=[int(x,0) for block in pat.findall(s) for x in block.split(',')];
    if not values:return s,None
    assert 'def '+prefix+'Read (i : Nat)' in s
    stats={'rows':len(values),'g':group,'w':[],'offset_groups':0}
    tag=prefix+'Block';chunks=[]
    for i in range(0,len(values),group):
        code,word=encode(values[i:i+group],group);stats['offset_groups']+=int(code>=65536);chunks.append((i//group,f'(0x{code:x},0x{word:x})'))
    pages=[];prog=[]
    for i in range(0,len(chunks),pg):
        name=f'{tag}{i//pg}';pages.append((i,f'{name} q'));prog.append(f'private def {name} (q : Nat) : Nat × Nat := '+balance(chunks[i:i+pg]))
    prog+= [f'def {prefix}Read (i : Nat) : Nat :=',f'  let q := i >>> {int(log2(group))}',f'  let k := i &&& {group-1}', '  match '+balance(pages)+' with','  | (tag,word) =>','    if tag < 65536 then (word >>> (tag*k)) % (1 <<< tag) else','    let offsetCode := tag-65536','    let stride := offsetCode % 32','    let offsets := offsetCode >>> (5+stride*k)','    let mask := (1 <<< stride)-1','    let start := offsets &&& mask','    let width := ((offsets >>> stride) &&& mask)-start','    (word >>> start) % (1 <<< width)']
    s=pat.sub('',s);s=re.sub(r'^def '+prefix+r'Read \(i : Nat\)[^\n]*$',lambda _: '\n'.join(prog),s,flags=re.M);return s,stats

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--group',type=int,default=16);ns=ap.parse_args();s=ns.source.read_text();stats={}
 for prefix in ['lit','reason','pair','setPair','groupIndex','litPair','reasonPair','reasonHi']:
    s,t=pack_table(s,prefix,ns.group);stats[prefix]=t
 ns.output.write_text(s);print('source',ns.source.stat().st_size,'result',ns.output.stat().st_size,stats)
