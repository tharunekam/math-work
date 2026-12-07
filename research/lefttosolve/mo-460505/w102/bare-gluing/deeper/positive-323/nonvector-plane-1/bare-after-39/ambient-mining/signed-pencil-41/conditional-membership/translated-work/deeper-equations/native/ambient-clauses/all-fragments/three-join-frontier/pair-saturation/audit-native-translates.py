"""Replay a pair of native tables against a chronological signed membership proof."""
from array import array
from hashlib import sha256
from pathlib import Path
import argparse,json,struct,sys
N=2187
def add(a,b):return sum(((a//q+b//q)%3)*q for q in (1,3,9,27,81,243,729))
negative=[add(d,d) for d in range(N)]
def axis(x,y):
    d=add(x,negative[y])
    return min(d,negative[d])
def family(d,t):return min(d,axis(0,add(d,t)),axis(d,t))*N+t
def pack(q):return json.dumps(q,separators=(',',':'))+'\n'
def main():
    ap=argparse.ArgumentParser();ap.add_argument('work',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--partner',type=int,default=870);a=ap.parse_args();w=a.work
    raw=(w/'export.groups').read_bytes();flags=(w/'physical-6118.bin').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    ids=array('I');ids.frombytes(raw);del raw
    if sys.byteorder!='little':ids.byteswap()
    base=bytearray(len(flags))
    for k,v in zip(ids,flags):base[k]|=v
    assert 3 not in base
    orig=dict(tuple(map(int,line.split())) for line in (w/'native-initial.txt').read_text().splitlines());assert len(orig)==109
    bank=(w/'native.bin').read_bytes();assert sha256(bank).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    tables={};left=[];right=[]
    for m,r,*data in struct.iter_unpack('<BH'+'HH'*13,bank):
        if m in (19,33):
            tables[m,r]=dict(zip(data[::2],data[1::2]));(left if m==19 else right).append(r)
    bitmap=(w/'three-pairs-residual.bin').read_bytes();assert sha256(bitmap).hexdigest()=='b80f5c3669aaaad4b54dd9332211eb2a9cb9b13ce482c45856f06f75f1b9aeb7'
    j=right.index(a.partner);expected=[r for i,r in enumerate(left) if bitmap[206*i+j//8]>>(j%8)&1]
    if a.partner==870:assert len(expected)==62
    verified=[];open_rows=[];pending=[]
    for row in expected:
        source=w/f'translated-{row}-{a.partner}.txt'
        if not source.exists():pending.append(row);continue
        lines=source.read_text().splitlines();head=lines[0].split()
        assert [int(x) for x in head[1:3]]==[row,a.partner]
        if head[0]=='translated-open':open_rows.append([row,*map(int,head[3:])]);continue
        assert head[0] in ('opposite','capacity','translated-conflict')
        n=int(lines[1]);assert len(lines)==n+(2 if head[0]=="translated-conflict" else 3)
        labels=dict(orig)
        for key in [(19,row),(33,a.partner)]:
            for d,t in tables[key].items():assert labels.setdefault(d,t)==t
        edges=[list(map(int,x.split())) for x in lines[2:2+n]];parent={};polarities={};used=set();conditional=0
        def root(k):
            q=k
            while q in parent:q=parent[q]
            while k!=q:prev=parent[k];parent[k]=q;k=prev
            return q
        def pole(k):return polarities.get(k,base[k])
        for f,x,y,z,d,t in edges:
            assert 0<=f<3481 and all(0<=v<N for v in (x,y,z,d,t))
            assert len({x,y,z})==3 and axis(x,y)==d and add(x,add(y,z))==t and labels[d]==t
            assert all(labels[axis(u,v)]==t for u,v in ((x,y),(x,z),(y,z)))
            anchor=ids[f*N+x];assert pole(root(anchor))&1
            if base[anchor]!=1:conditional+=1
            if d not in orig:used.add(family(d,t))
            p,q=root(ids[f*N+y]),root(ids[f*N+z]);assert p!=q
            a1,a2=pole(p),pole(q);parent[q]=p;polarities[p]=a1|a2
        if head[0]=='translated-conflict':
            geo=json.loads(source.with_suffix('.geometry.json').read_text())
            assert geo['native_rows']==[[19,row],[33,a.partner]]
            g=geo['witness'];leftmark,rightmark,offset=g['left'],g['right'],g['translation']
            assert 0<=leftmark<3481 and 0<=rightmark<3481 and 0<=offset<N
            assert leftmark!=rightmark or offset
            def is_marked(f,x,value):
                return 0<=x<N and pole(root(ids[f*N+x]))&value
            def on_left(x):return is_marked(leftmark,x,1)
            def on_right(x):return is_marked(rightmark,add(x,negative[offset]),1)
            points=g['shared'];assert len(points)==len(set(points))
            assert all(on_left(x) and on_right(x) for x in points)
            if g['equality_reason']=='four-shared':
                assert len(points)==4
            else:
                assert g['equality_reason']=='noncollinear' and len(points)==3
                x,y,z=points;t=add(x,add(y,z))
                directions=[axis(x,y),axis(y,z),axis(z,x)]
                viable=sorted((d for d in directions if d in labels and labels[d]!=t),key=lambda d:(d not in orig,d))
                assert viable
                d=viable[0]
                if d not in orig:used.add(family(d,labels[d]))
            reason,endpoint=g['contradiction']
            if reason=='outside-right':
                assert on_left(endpoint) and is_marked(rightmark,add(endpoint,negative[offset]),2)
            elif reason=='outside-left':
                assert on_right(endpoint) and is_marked(leftmark,endpoint,2)
            else:
                assert reason=='capacity' and len(endpoint)==len(set(endpoint))==28
                assert all(on_left(x) or on_right(x) for x in endpoint)
            assert all(pole(root(ids[k]))&v for k,v in geo['required_memberships'])
            final=g
        else:final=list(map(int,lines[-1].split()))
        if head[0]=='opposite':
            p,q=final;assert base[p]==1 and base[q]==2 and root(p)==root(q) and pole(root(p))==3
        elif head[0]=='capacity':
            f,*points=final;assert 0<=f<3481 and len(set(points))==len(points)==28
            assert all(0<=x<N and pole(root(ids[f*N+x]))&1 for x in points)
        verified.append({'native_rows':[[19,row],[33,a.partner]],'reason':head[0],'nonoriginal_canonical_signed_families':sorted(used),'conditional_anchors':conditional,'steps':edges,'conclusion':final})
    obj={'specimen':323,'support33_native_row':a.partner,'earlier_three_join_frontier_sha256':sha256(bitmap).hexdigest(),'eligible_support19_rows':expected,'verified_exclusions':verified,'no_translated_conflict_found':open_rows,'pending_support19_rows':pending,'verified_signed_joins':sum(len(q['steps']) for q in verified),'genuinely_conditional_anchors':sum(q['conditional_anchors'] for q in verified)}
    a.output.write_text(pack(obj))
    print('eligible',len(expected),'verified rejections',len(verified),'producer-open',len(open_rows),'pending',len(pending),'signed joins',obj['verified_signed_joins'],'conditional anchors',obj['genuinely_conditional_anchors'],flush=True)
if __name__=='__main__':main()
