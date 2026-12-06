"""Rebuild every literal coloring tree and exhaustively verify the registered case partition."""
from pathlib import Path
import argparse
import hashlib
import json
import re
from compact_parallel import extent
from packet_nat import audit
from render import gitblob
from render_balanced import EVENS,extra,data_by_case
from render_reduction import BASE,ID

tokens=re.compile(r'\s*(?:\(br (\d+)|\(chunk (\d+) (0x[0-9a-f]+)\)|(\)))')
def expression(data):
    scan=0;stk=['tree'];tree=bytearray();chunks=0
    while stk:
        m=tokens.match(data,scan);assert m is not None,scan
        scan=m.end();top=stk.pop()
        if m[1]:
            assert top=='tree';cell=int(m[1]);assert cell<218
            tree.append(cell);stk.extend([')','tree','tree'])
        elif m[2]:
            assert top=='tree'
            decoded,tail=audit(int(m[3],16),int(m[2]))
            assert not tail;tree.extend(decoded);chunks+=1
        else:assert top==')'
    assert not data[scan:].strip()
    assert extent(tree,0)==len(tree)
    return bytes(tree),chunks
def check(root,compact):
    groups=json.loads((root/'groups.json').read_text())
    assert sorted(k for g in groups for k in g)==list(range(len(EVENS)+1))
    case_counts=[0]*len(groups)
    for mask in range(1<<len(EVENS)):
        sat=[]
        for j,g in enumerate(groups):
            for k in g:
                if all(bool(mask&(1<<EVENS.index(i)))==b for i,b in extra(k)):
                    sat.append(j)
        assert len(sat)==1
        case_counts[sat[0]]+=1
    branches=data_by_case(compact.read_bytes())
    reports=[]
    for j,g in enumerate(groups):
        f=root/'proofs'/(ID+f'.H{j+1}.lean');bs=f.read_bytes();text=bs.decode()
        assert len(bs)<=524288 and '"' not in text
        count=0;cn=0
        for n,k in enumerate(g):
            units=BASE+extra(k)
            for c,label in [(True,'red'),(False,'blue')]:
                mask=int(re.search(fr'def {label}{n} : Nat := (0x[0-9a-f]+)',text)[1],16)
                assert mask==sum(1<<i for i,b in units if b==c)
            mark=re.search(fr'private theorem closed{n} : ClosedState 218 \(red{n}, blue{n}\) :=\s*(.*?)\s*private theorem goal{n}\b',text,re.S)
            decoded,chunks=expression(mark[1]);assert decoded==branches[k]
            count+=decoded.count(255);cn+=chunks
        reports.append(dict(role=f'H{j+1}',path='proofs/'+f.name,bytes=len(bs),sha256=hashlib.sha256(bs).hexdigest(),git_blob=gitblob(bs),kernel_chunks=cn,terminal_lanes=count,first_red_profiles=g))
    r=root/'reductions'/(ID+'.lean');rb=r.read_bytes();reports.insert(0,dict(role='reduction',path='reductions/'+r.name,bytes=len(rb),sha256=hashlib.sha256(rb).hexdigest(),git_blob=gitblob(rb)))
    return dict(assignment_count=1<<len(EVENS),case_assignment_counts=case_counts,compact_tree_sha256=hashlib.sha256(compact.read_bytes()).hexdigest(),checked_files=reports)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('root',type=Path);p.add_argument('tree',type=Path);a=p.parse_args();print(json.dumps(check(a.root,a.tree),indent=2))
