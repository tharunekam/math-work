"""Produce bottom-up kernel-checkable exact signed-gap certificates over rational powers."""
import argparse
from math import ceil
from pathlib import Path


def certificate(terms, cutoff, cap):
    nodes=[]
    reached={}
    num,den=4*2**cutoff,3**cutoff
    def visit(s):
        if s in reached:
            return reached[s]
        k,d,v,p,n,last=s
        margin=abs(v)*den-num*3**d
        assert margin>0
        e=d
        children=[]
        if k:
            opposite=k if cap is None else (cap-n if v>0 else cap-p)
            while opposite*2**e*den>margin*3**(e-d):
                for plus in [False,True]:
                    if cap is not None and ((p if plus else n)>=cap or (e==d and plus!=last)):
                        continue
                    x=v*3**(e-d)+(2**e if plus else -2**e)
                    if x:
                        t=(k-1,e,x,p+int(plus),n+int(not plus),plus)
                        child=visit(t)
                        if child not in children:
                            children.append(child)
                e+=1
        i=len(nodes)
        reached[s]=i
        nodes.append((s,e,children))
        return i
    root=visit((terms-1,0,1,1,0,True))
    return nodes,root


def emit(folder,name,terms,cutoff,cap,chunk=80):
    nodes,root=certificate(terms,cutoff,cap)
    previous='TargetGapCertificate'
    for start in range(0,len(nodes),chunk):
        module=name+f'Part{start//chunk:03d}'
        lines=['module','prelude','public import '+previous,'','@[expose] public section',
               'namespace Erdos41.'+name,'open TargetGapCertificate','']
        if not start:
            field='none' if cap is None else f'(some {cap})'
            lines+= [f'def config : Config := ⟨4*2^{cutoff},3^{cutoff},{field}⟩','']
        for i in range(start,min(start+chunk,len(nodes))):
            (k,d,v,p,n,plus),stop,children=nodes[i]
            labels=[f's{j}' for j in children]
            lines.extend([f'def s{i} : State := ⟨{k},{d},{v},{p},{n},{str(plus).lower()}⟩',
                    f'theorem c{i} : Certified config s{i} := by',
                    f'  apply Certified.node s{i} {stop} ['+','.join(labels)+']',
                    '  · rfl','  · intro t ht'])
            if not children:
                lines+= ['    exact False.elim (List.not_mem_nil ht)']
            elif len(children)==1:
                j=children[0]
                lines.extend(['    have e : t=s'+str(j)+' := List.mem_singleton.mp ht',
                              f'    exact e.symm ▸ c{j}'])
            else:
                lines.extend(['    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht',
                              '    rcases ht with '+'|'.join(['h']*len(children))])
                for j in children:
                    lines+=[f'    · exact h.symm ▸ c{j}']
            lines+=['']
        lines+=['end Erdos41.'+name]
        (folder/(module+'.lean')).write_text('\n'.join(lines)+'\n')
        previous=module
    lines=['module','prelude','public import '+previous,'','@[expose] public section',
           'namespace Erdos41.'+name,'open TargetGapCertificate',
           f'theorem root : Certified config ⟨{terms-1},0,1,1,0,true⟩ := c{root}',
           'end Erdos41.'+name,'#print axioms Erdos41.'+name+'.root']
    (folder/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    print(name,len(nodes),'states',ceil(len(nodes)/chunk),'parts',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',type=Path)
    p.add_argument('which',choices=['small','large'])
    a=p.parse_args()
    if a.which=='small':
        emit(a.stage,'TargetGapThree',3,14,None)
    else:
        emit(a.stage,'TargetGapEight',8,48,4)
