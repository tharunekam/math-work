import math,json,itertools
W=360360
# Trial divisor enumeration independent of factorization library.
def tau(n):
    return sum(1+(i*i!=n) for i in range(1,math.isqrt(n)+1) if n%i==0)

def solve(q,E,ps):
    M=W*math.prod(ps); L=math.lcm(W,E); C=2*tau(M)-3
    # A rule stores the first j for which the listed subset alone violates.
    rules=[{} for _ in range(8)]
    for j in range(1,C+1):
        t=tau(math.gcd(j,W))
        assert 2*t<=j+2
        for mask in range(1,8):
            if 2*t*2**mask.bit_count()>j+2:
                key=tuple(j%p for i,p in enumerate(ps) if mask>>i&1)
                rules[mask].setdefault(key,j)
    def hits(rs, masks):
        return [rules[m].get(tuple(rs[i] for i in range(3) if m>>i&1)) for m in masks]
    def status(rs,masks): return not any(hits(rs,masks))
    # ell modulo L; choose only reduced classes in the exponent progression.
    groups={}
    for a in range(1,L,E):
        if math.gcd(a,L)!=1: continue
        if q==11:
            if pow(a,5,11)!=1:continue
            opt=[p for p in (5,7,13) if a%p==1]
            if any(a%p not in (1,b) for p,b in [(5,3),(7,6),(13,6)]):continue
            if len(opt)>2:continue
            label='q11:'+','.join(map(str,opt))
            allowed=tuple(m for m in range(8) if m.bit_count()<=2-len(opt))
        else:
            if pow(a,5,11)!=1:continue
            if a%9==1 and a%13==10:
                label='q7:fixed';allowed=(0,)
            elif a%9 in (2,5,8) and a%13 in (4,6,10):
                # p=17 is the only selected prime with p=+/-1 mod9.
                allow17=(7*pow(110*a*17,4,13)+2*pow(a,5,13))%13==2
                label='q7:free'+('17' if allow17 else '0')
                allowed=(0,1) if allow17 else (0,)
            else:continue
        groups.setdefault((label,allowed),[]).append(a)
    rows=[]
    for aa in itertools.product(*(range(1,p) for p in ps)):
        x=tuple((2*pow(a,5,p)-2)%p for a,p in zip(aa,ps))
        vals=[tuple((v+(0 if m>>i&1 else q))%p for i,(v,p) in enumerate(zip(x,ps))) for m in range(8)]
        single=[m for m in range(8) if status(vals[m],(1,2,4))]
        joint=[m for m in single if status(vals[m],range(1,8))]
        rows.append((aa,single,joint))
    out=[]
    for (label,allowed),classes in sorted(groups.items()):
        hist=dict(single_impossible=0,support_impossible=0,joint_impossible=0,pass_count=0)
        example=None
        for aa,single,joint in rows:
            if not single:hist['single_impossible']+=1
            elif not set(single)&set(allowed):
                hist['support_impossible']+=1
                if example is None:example={'a':aa,'single_masks':single}
            elif not set(joint)&set(allowed):hist['joint_impossible']+=1
            else:hist['pass_count']+=1
        assert sum(hist.values())==len(rows)
        out.append({'label':label,'wheel_classes':len(classes),'wheel_representative':classes[0],'allowed_masks':allowed,'per_wheel_class':hist,'support_example':example})
    return {'q':q,'E':E,'p':ps,'L':L,'M':M,'cutoff':C,'rule_counts':[len(r) for r in rules],'groups':out}
print(json.dumps([solve(7,560,(17,29,41)),solve(11,144,(17,19,37))],sort_keys=True,separators=(',',':')))
