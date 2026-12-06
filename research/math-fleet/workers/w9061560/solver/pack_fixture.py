"""Read a binary branching certificate and encode a bounded leaf block as a natural."""
from dataclasses import dataclass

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

