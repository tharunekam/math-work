"""Serialize a checked red/blue decision tree in the source form consumed by `collect`."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json

ALPHABET=''.join(chr(i) for i in range(33,127) if i not in (34,92))

def encode(n,mode):
    if mode=='hex':return hex(n)
    digits=[]
    while n:
        n,d=divmod(n,len(ALPHABET));digits.append(ALPHABET[d])
    return '"'+''.join(digits)+'"'

def decode(text):
    v=0
    for c in reversed(text[1:-1]):v=v*len(ALPHABET)+ALPHABET.index(c)
    return v

DECODER='''private def unpackCode (s : String) : Nat :=
  s.toList.foldr (fun c tail =>
    let n := c.toNat
    let digit := if n < 34 then n - 33 else if n < 92 then n - 34 else n - 35
    digit + 92 * tail) 0
'''
@dataclass(slots=True)
class Node:
    p:int
    size:int=1
    height:int=0
    long:bool=False
    left:'Node|None'=None
    right:'Node|None'=None

def parse(tree):
    it=iter(tree)
    def node():
        p=next(it)
        if p in (254,255):return Node(p,long=p==254)
        if p>=218:raise ValueError(f'cell {p} outside progression interval')
        a,b=node(),node()
        return Node(p,a.size+b.size,max(a.height,b.height)+1,a.long or b.long,a,b)
    root=node()
    if next(it,None) is not None:raise ValueError('trailing decisions')
    return root

def code(node):
    if node.p>=254:return 0,1
    a,aw=code(node.left);b,bw=code(node.right)
    return 1+(node.p<<1)+(a<<9)+(b<<(aw+9)),9+aw+bw

def render(root,mode):
    chunks=[];stats={'blocks':0,'leaves':root.size,'slow_blocks':0,'max_height':0,'max_width':0}
    def go(n):
        if n.size>128:
            chunks.append(f'(br {n.p}\n');go(n.left);chunks.append('\n');go(n.right);chunks.append(')');return
        c,_=code(n);g=(n.size-1).bit_length();arg=encode(c,mode)
        if mode!='hex':assert decode(arg)==c
        name=('slow'if n.long else 'k')+('S'if mode!='hex'else '')
        chunks.append(f'({name} {g} {n.height} {arg})')
        stats['blocks']+=1;stats['slow_blocks']+=n.long
        stats['max_height']=max(stats['max_height'],n.height);stats['max_width']=max(stats['max_width'],g)
    go(root);return ''.join(chunks),stats

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('tree',type=Path);p.add_argument('out',type=Path);p.add_argument('--mode',choices=['hex','base92'],default='hex');args=p.parse_args()
    text,stats=render(parse(args.tree.read_bytes()),args.mode);args.out.write_text(text+'\n');stats['bytes']=args.out.stat().st_size;print(json.dumps(stats,sort_keys=True))
