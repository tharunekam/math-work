"""Decode the real extended packet and exercise long rows on a tiny complete cover."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

import extended as ext

HERE=Path(__file__).resolve().parent
BASE=HERE/'controls'
phys=ext.phys


def audit():
    model=json.loads((BASE/'extended-C90.model.json').read_bytes())
    data=(BASE/'extended-C90.dlx').read_bytes()
    assert sha256(data).hexdigest()==model['problem_sha256']
    lines=data.splitlines()
    old=(BASE/'C90.dlx').read_bytes().splitlines()
    cols,ncomp,nrows=map(int,lines[0].split())
    base=model['base_rows']
    assert lines[1:1+base]==old[1:] and nrows==len(lines)-1
    n=model['free_slots']
    assert cols==2*n+1 and ncomp==model['chain_components']
    rows=[]
    for line in lines[1:]:
        nc,ne,*tokens=map(int,line.split())
        tail,head=tokens[:ne],tokens[ne:2*ne]
        es=tuple((model['tail_labels'][a],model['head_labels'][b-n]) for a,b in zip(tail,head))
        S=sum(es[0])
        assert len(es)==ne and len({abs(a-b) for a,b in es})==ne
        assert all(a+b==S for a,b in es) and sum(Fraction(1,b-a) for a,b in es)==0
        assert tokens[2*ne:nc]==([2*n] if S%2 else [])
        assert tokens[nc:]==[v for a,b in zip(tail,head) for v in
                              (model['tail_components'][a],model['head_components'][b-n])]
        rows.append((S,es))
    assert sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==model['row_catalog_sha256']
    assert len({tuple(sorted(r)) for _,r in rows})==len(rows)
    # Independent center/scale enumeration. Check both propagated arc support and
    # absence of real directed loops by an explicit next-vertex walk.
    comp,_,_,_,O,I=phys.free_chains(90,0,10,None)
    root=ext.native.baseline.phys
    support,_=root.propagate([(a,b) for a in O for b in I if a!=b and comp[a]!=comp[b]
                              and (a%2==b%2 or a%2==0)])
    support=set(support)
    roof=max(O|I)
    expected=set()
    for shape in ext.shapes():
        for p in range(roof+1):
            scale_bound=min(p,roof-p)//max(map(abs,shape))
            for scale in range(-scale_bound,scale_bound+1):
                if not scale:
                    continue
                es=tuple(sorted((p-j*scale,p+j*scale) for j in shape))
                if not all(e in support for e in es):
                    continue
                nxt={comp[a]:comp[b] for a,b in es}
                assert len(nxt)==len(set(nxt.values()))==len(es)
                ok=True
                for start in nxt:
                    v=start;seen=set()
                    while v in nxt:
                        if v in seen:
                            ok=False;break
                        seen.add(v);v=nxt[v]
                if ok:
                    expected.add((2*p,es))
    assert expected==set(rows[base:])
    return dict(C=90,baseline_rows_in_identical_order=base,additional_rows=len(expected),
                added_rows_by_family=[r['count'] for r in model['extra_families']],
                rows_by_kind=model['rows_by_kind'],row_catalog_sha256=model['row_catalog_sha256'],
                packet_sha256=model['problem_sha256'],raw_native_records_match_fraction_and_components=True,
                alternative_center_scale_walk_agrees=True)


def synthetic():
    shapes=ext.shapes()
    q=[(22,25),(26,21),(28,19),(46,1)]
    shape5=next(s for s in shapes if len(s)==5)
    shape6=next(s for s in shapes if len(s)==6)
    rows=[(47,q),(200,[(100-j,100+j) for j in shape5]),(400,[(200-j,200+j) for j in shape6])]
    edges=[e for _,row in rows for e in row];n=len(edges)
    assert n==15 and len({u for e in edges for u in e})==2*n
    # Fifteen synthetic edges complete five disjoint 3-edge paths on twenty components.
    slots=dict(tail_labels=[a for a,b in edges],head_labels=[b for a,b in edges])
    with TemporaryDirectory(dir=HERE) as d:
        tmp=Path(d)
        problem=tmp/'test.dlx'
        with problem.open('w') as output:
            print(2*n+1,20,len(rows),file=output)
            offset=0
            for S,es in rows:
                ix=list(range(offset,offset+len(es)));offset+=len(es)
                cc=ix+[n+j for j in ix]+([2*n] if S%2 else [])
                vv=[v for j in ix for v in (4*(j//3)+j%3,4*(j//3)+j%3+1)]
                print(len(cc),len(es),*cc,*vv,file=output)
        p=subprocess.run([str(ext.native.DEFAULT_BINARY),str(problem),'2','0','0'],
                         text=True,capture_output=True,check=True)
        result=json.loads(p.stdout)
        assert result['status']=='FOUND'
        selected=ext.native.check_solution(slots,rows,result['row_ids'])
        assert set(selected)==set(edges)
        # The deliberately synthetic fixture cannot masquerade as an actual C90 cap.
        # Exercise the real persistence + downstream degree gate without overriding it.
        info=dict(C=90,shift=0,sink=10,core_id=None)
        try:
            phys.save_incumbent(info,tmp/'test',selected)
        except (AssertionError,ValueError) as e:
            physical_error=str(e)
        else:
            raise AssertionError('synthetic fixture unexpectedly passed actual cap degree check')
        assert (tmp/'test.candidate.json').is_file() and not (tmp/'test.upper.json').exists()
    return dict(status='FOUND',row_lengths=[4,5,6],paths=5,selected_row_ids=result['row_ids'],
                exact_rational_and_degree_row_check=True,downstream_candidate_writer_reached=True,
                real_cap_gate_rejected_synthetic=True,rejection=physical_error,
                genuine_cap_or_48_replay=False)


if __name__=='__main__':
    print(json.dumps(dict(real_build=audit(),synthetic=synthetic(),physical_search_performed=False),
                     sort_keys=True,indent=2))
