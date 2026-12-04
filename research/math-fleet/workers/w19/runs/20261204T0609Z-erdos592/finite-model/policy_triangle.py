"""Direct parametric triangle for the nonflat restricted policy (no search)."""
from gluing import verify_profiles
from hard_causal_headers import tree

def pair(k):
    assert isinstance(k,int) and k>=1
    return (1,1,1,2,1,3,2)+(1,)*(k+1),(1,3)+(1,)*(k+5)

def construct(u,v):
    assert 1<=u and u+5<=v
    d=v-u
    AT,BT,CT=(0,3),(1,3),(2,3);BS,CS,AS,CF=(1,2),(2,2),(0,2),(2,1)
    marks=((AT,BT,CT)*2+(AT,)+(BS,CS)*4+(BS,)+(CT,BT,AT)*(u+5)+(CT,BT)+
           (AS,CF)*(d-1)+(AS,CT,AT)+(BS,CS)*(d-5)+(BS,))
    # Every A- or B-mark also belongs to its second (AC or BC-X) view.
    # C has exactly two top groups, containing two marks in the first and
    # all remaining marks in the second; each lies in one leaf block.
    cx=[0,0,0];w=[]
    xv=pair(v)[0]
    for owner,mask in marks:
        idx=cx[owner];cx[owner]+=1
        h=0 if idx==0 else xv[idx-1] if owner<2 else 3 if idx==2 else 1
        w.append((owner,mask,h))
    verify_profiles((pair(u),pair(v),pair(v)),3,w)
    physical=[tree((h,m) for o,m,h in w if o==i) for i in range(3)]
    expected=[[[[3]*4,[3]*2],[[3],[3]*(u+1)+[2]*d+[3]]],
              [[[3,3,2,2],[2,2]],[[2],[3]*(u+6)+[2]*(d-4)]],
              [[[3,3]],[[2]*4+[3]*(u+6)+[1]*(d-1)+[3]+[2]*(d-5)]]]
    assert physical==expected
    return {'u':u,'v':v,'retained_events':len(w),'owner_events':cx,'all_six_profiles':True,'all_three_nested_headers':True}
if __name__=='__main__':
    import json
    print(json.dumps({'scope':'Algebraic cut word, nested headers, all clock and gap projections; no target search, no full ordinal theorem.',
                      'cases':[construct(u,v) for u,v in [(1,6),(1,100),(35,41),(32,192),(125,130),(479,999)]]},indent=2))
