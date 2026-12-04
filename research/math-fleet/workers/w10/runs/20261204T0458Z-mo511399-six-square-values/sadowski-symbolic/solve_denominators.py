"""Enumerate the exact finite resultant-divisor possibilities for recorded sections."""
import json,math,sys
from pathlib import Path
import sympy as S
from sympy.polys.domains import QQ
import norm_sections as ns

t=S.Symbol('t');z=S.Symbol('z')
def coeff_positive(p,at=1):
    c=S.Poly(S.expand(p.subs(t,z+at)),z,domain=QQ).all_coeffs()
    return all(x>=0 for x in c) and c[-1]>0
def integer_eval(coeffs,x):
    v=0
    for c in coeffs:v=v*x+c
    return v
def candidates(Q,R,factors,cap=200000):
    Q=S.Poly(Q,t,domain=S.ZZ)
    if Q.LC()<0:Q=-Q
    coeff=[int(v) for v in Q.all_coeffs()]
    lead=coeff[0];start=2+max(((abs(c)+lead-1)//lead for c in coeff[1:]),default=0)
    assert coeff_positive(Q.as_expr(),start) and coeff_positive(S.diff(Q.as_expr(),t),start)
    count=math.prod(e+1 for p,e in factors.items() if p>1)
    if count>cap:return None,{'skipped_divisors':count}
    divs=[1]
    for p,e in factors.items():
        if p<0:continue
        divs=[d*p**i for d in divs for i in range(e+1)]
    assert len(divs)==count and math.prod(p**e for p,e in factors.items() if p>0)==abs(R)
    ans={i for i in range(1,start) if integer_eval(coeff,i) and R%integer_eval(coeff,i)==0}
    lo_value=integer_eval(coeff,start)
    for d in sorted(divs):
        if d<lo_value:continue
        low,high=start,start
        while integer_eval(coeff,high)<d:high*=2
        while low<high:
            mid=(low+high)//2
            if integer_eval(coeff,mid)<d:low=mid+1
            else:high=mid
        if integer_eval(coeff,low)==d:ans.add(low)
    return sorted(ans),{'divisor_count':count,'monotonic_start':start}

def classify(key,r):
    A=S.sympify(r['integer_A']);B=S.sympify(r['integer_B']);Q0=S.sympify(r['original_denominator'])
    N=S.sympify(r['necessary_numerator']);Q=S.sympify(r['necessary_denominator'])
    norm=S.expand(A*A-(33*t*t+46*t+17)*B*B)
    out={'section':key,'necessary_denominator':str(Q)}
    if coeff_positive(Q0) and coeff_positive(-A) and coeff_positive(norm):
        return {**out,'classification':'both conjugate coordinates strictly negative for every t>=1',
                'certificate':'Q, -A and A²-D B² have strictly positive constant and nonnegative coefficients after t=z+1.'}
    a=ns.F.from_expr(S.sympify(r['a']));b=ns.F.from_expr(S.sympify(r['b']))
    known=[ns.K(0),ns.K(ns.t),ns.K(4*ns.t+1),ns.K((21*ns.t+13)/2,S.Rational(3,2)),ns.K((21*ns.t+13)/2,-S.Rational(3,2)),ns.K((16*ns.t**2+20*ns.t+5)*(144*ns.t**3+276*ns.t**2+157*ns.t+24))]
    if ns.K(a,b) in known:return {**out,'classification':'identically one of the known inputs (including zero)'}
    if S.degree(Q,t)==0:return {**out,'classification':'unresolved: necessary denominator constant'}
    factors={int(p):e for p,e in r['resultant_factors'].items()}
    if not all(p==-1 or S.isprime(p) for p in factors):return {**out,'classification':'unresolved: resultant not fully factored'}
    poss,meta=candidates(Q,int(r['resultant']),factors)
    if poss is None:return {**out,'classification':'unresolved: divisor budget','meta':meta}
    # Poles are exceptions to the division and are retained for separate exact evaluation.
    poles=sorted(int(v) for v in S.ground_roots(Q0,t) if v.is_Integer and v>0)
    good=[]
    for tt in sorted(set(poss+poles)):
        ss=math.isqrt(33*tt*tt+46*tt+17)
        if ss*ss!=33*tt*tt+46*tt+17:continue
        vals=[]
        for sign in (1,-1):
            try:x=ns.K(a,b).at(tt,sign*ss)
            except ZeroDivisionError:vals.append({'s_sign':sign,'pole':True});continue
            isint=x.denominator==1
            row={'s_sign':sign,'x':str(x),'positive_integer':bool(isint and x>0)}
            if isint and x>0:
                xi=int(x);bb=12*tt+7;cc=12*tt*tt+19*tt+8
                y=math.isqrt((xi+1)*(bb*xi+1)*(cc*xi+1));assert y*y==(xi+1)*(bb*xi+1)*(cc*xi+1)
                knownxs={tt,4*tt+1,(21*tt+13+3*ss)//2,(21*tt+13-3*ss)//2,(16*tt*tt+20*tt+5)*(144*tt**3+276*tt*tt+157*tt+24)}
                row.update(y=str(y),new_witness=xi not in knownxs)
            vals.append(row)
        good.append({'t':str(tt),'s':str(ss),'values':vals})
    return {**out,'classification':'finite necessary values completely enumerated','meta':meta,
            'positive_integer_t_candidates':[str(v) for v in poss],'positive_denominator_roots':poles,'pell_specializations':good}

if __name__=='__main__':
    dest=Path(sys.argv[1]);records=[]
    for name in sys.argv[2:]:
        for key,r in json.loads(Path(name).read_text()).items():
            q=classify(key,r);records.append(q);print(key,q['classification'],q.get('pell_specializations',[]),flush=True)
            dest.write_text(json.dumps({'records':records,'original_problem_solved':False},indent=2)+'\n')
