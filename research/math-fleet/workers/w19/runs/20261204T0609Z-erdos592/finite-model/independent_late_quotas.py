"""A local-quota three-tree schedule for unrelated, arbitrarily late tails."""
from gluing import verify_profiles
from hard_causal_headers import tree

def profile(k):
    assert isinstance(k,int) and k>=0
    return (1,1,1,2,1,3,2)+(1,)*(k+1),(1,3)+(1,)*(k+5)

def schedule(u,v,w):
    assert u>=0 and v>=0 and w>=4
    AT,BT,CT=(0,3),(1,3),(2,3);BS,CS,AS,CF,BF,AF=(1,2),(2,2),(0,2),(2,1),(1,1),(0,1)
    fixed=(AT,BT,CT)*2+(AT,)+(BS,CS)*4+(BS,)+(CT,BT,AT)*5
    final=(CS,BS)*(w-4)+(CT,BT)+(AS,CF)*v+(AT,)+(BF,AF)*u
    # The full physical skeleton after unmarked filler is removed.
    a=[[[3]*4,[3]*2],[[3],[3]+[2]*v+[3]+[1]*u]]
    b=[[[3,3,2,2],[2,2]],[[2],[3]*5+[2]*(w-4)+[3]+[1]*u]]
    c=[[[3,3]],[[2]*4+[3]*5+[2]*(w-4)+[3]+[1]*v]]
    def serialize(node,level):
        if level==0: return [(0,node)]
        xs=[]
        for child in node:
            cells=serialize(child,level-1)
            first_height,mask=cells[0]
            xs.append((level if xs else first_height,mask));xs.extend(cells[1:])
        return xs
    streams=[iter(serialize(q,3)) for q in (a,b,c)]
    actual=[]
    for owner,mask in fixed+final:
        h,seen=next(streams[owner])
        assert mask==seen
        actual.append((owner,mask,h))
    assert all(next(s,None) is None for s in streams)
    assert [tree((g,m) for i,m,g in actual if i==o) for o in range(3)]==[a,b,c]
    verify_profiles(tuple(map(profile,(u,v,w))),3,actual)
    return {'u_AB':u,'v_AC':v,'w_BC':w,'events':len(actual),'clock_and_six_height_projections':True,
            'three_complete_nested_headers':True}
if __name__=='__main__':
    import json
    print(json.dumps({'scope':'Explicit independent late-quota family; no parameter prediction or search. No full H3 classification.',
        'cases':[schedule(u,v,w) for u,v,w in [(0,0,4),(0,1,4),(2,1,5),(1,77,4),(140,0,4),
             (2,3,481),(301,92,105),(255,50,4),(100,100,100),(1050,17,995)]]},indent=2))
