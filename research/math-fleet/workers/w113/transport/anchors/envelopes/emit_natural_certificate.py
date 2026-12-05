"""Emit a standalone Lean certificate for the exact widened masses and energies."""
import argparse
from fractions import Fraction
import hashlib
from pathlib import Path
import re


def emit(numbers, certificate):
    raw=numbers.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7'
    text=raw.decode()
    centers=re.findall(r'⟨(\d+), #\[([\d, ]+)\], #\[[\d, ]+\]⟩',text)
    cost=re.search(r'^def orderedCost.*? := 2 \* \((.+)\)$',text,re.M)[1]
    edges=re.findall(r'coord x (\d+) \* coord x (\d+)',cost)
    codes=[tuple(map(int,r.split())) for r in certificate.read_text().splitlines()[1:]]
    assert len(centers)==len(codes)==1776 and len(edges)==28
    w=['w'+str(i) for i in range(13)];u=['u'+str(i) for i in range(13)]
    checks=['0 < d','0 < k',' + '.join(w)+' = d']+[f'{v} ≤ k * {c}' for v,c in zip(u,w)]
    checks+=['109 * (k*d) ≤ 210 * ('+' + '.join(u)+')',
             '25 * (2 * ('+' + '.join(f'u{i} * u{j}' for i,j in edges)+')) ≤ (k*d)^2']
    lines=['prelude','import Init.Data.Nat.Basic','','namespace W113N3Envelope',
           'set_option maxRecDepth 15000','set_option maxHeartbeats 0','',
           'def valid (d k '+' '.join(w+u)+' : Nat) : Bool :=',
           '  '+' &&\n  '.join('decide ('+c+')' for c in checks),'']
    groups=[]
    for start in range(0,len(codes),16):
        name=f'group{start//16:03}';groups.append(name)
        expressions=[]
        for (den,ws),(mask,pivot,a,b) in zip(centers[start:start+16],codes[start:start+16]):
            weights=list(map(int,ws.split(',')));assert len(weights)==13
            numerators=[x*b if mask>>i&1 else 0 for i,x in enumerate(weights)]
            if pivot<13:numerators[pivot]=a
            expressions.append('valid '+' '.join(map(str,[int(den),b,*weights,*numerators])))
        lines.extend(['def '+name+' : Bool :=','  '+' &&\n  '.join(expressions),
                      'theorem '+name+'_valid : '+name+' = true := rfl',''])
    def pair(names,typ):
        if len(names)==1:return names[0]+' = true' if typ else names[0]+'_valid'
        mid=len(names)//2;left=pair(names[:mid],typ);right=pair(names[mid:],typ)
        return ('('+left+' ∧ '+right+')') if typ else '(And.intro '+left+' '+right+')'
    lines.extend(['theorem all_envelopes_valid :', '  '+pair(groups,True)+' :=', '  '+pair(groups,False),
                  '#print axioms all_envelopes_valid','end W113N3Envelope',''])
    return '\n'.join(lines)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('numbers','certificate','output'):p.add_argument(k,type=Path)
    a=p.parse_args();a.output.write_text(emit(a.numbers,a.certificate))
