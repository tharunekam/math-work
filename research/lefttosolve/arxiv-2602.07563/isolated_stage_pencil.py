"""A parameter-uniform single-stage pencil and exact stage-three classification."""
import json
import sympy as s
from minimal_quotient import falling


def main():
    m=s.Symbol('m',positive=True)
    u,z=s.symbols('u z')
    st=m-3
    q3=(m-2)*(m-1)/m**2
    q2=(m-2)/m+(m-2)/(m-1)-2*q3
    q1=s.factor(1-q2-q3)
    probs=[s.factor(v) for v in (q1,q2,q3)]
    F=[s.Integer(1)]
    for h in range(1,4): F.append(s.factor((st+h*F[-1])/(st+h-u*h)))
    den=s.prod(1-u*h/(st+h) for h in range(1,4))
    P=s.factor(den*sum(q*f for q,f in zip(probs,F[1:])))
    tau=(3*m-2)/(m*(m-1));delta=(2*m+1)/(m**2*(m-1))
    assert s.cancel(P-(1-tau*u+delta*u**2))==0
    # Independently construct the stage-three diagonal block of the original pencil.
    c={}
    for i in range(4):
        for j in range(i+1):
            if i==0:c[i,j]=s.Integer(1)
            elif i==j:c[i,j]=s.Integer(1)
            else:c[i,j]=s.factor(c.get((i-1,j),0)/(m-j)+c.get((i-1,j-1),0))
    alphas=[(3-j)/(m-j) for j in range(3)]
    A=s.diag(*alphas)
    A[1,0]=alphas[0];A[2,1]=alphas[1]
    v=s.Matrix([c[3,j]/falling(m,j) for j in range(3)])
    E=A-falling(m,2)*v*s.Matrix([[0,0,1]])
    assert s.cancel(E.charpoly(z).as_expr()-z*(z**2-tau*z+delta))==0
    discriminant=s.factor(tau**2-4*delta)
    assert s.cancel(discriminant-(m**2-8*m+8)/(m**2*(m-1)**2))==0
    assert s.cancel((2/m)**2-tau*(2/m)+delta-1/(m**2*(m-1)))==0
    first_negative={}
    for mm in range(3,7):
        t=tau.subs(m,mm);d=delta.subs(m,mm);a,b=s.Integer(2),t
        for r in range(2,20):
            a,b=b,s.factor(t*b-d*a)
            if b<0:
                first_negative[str(mm)]={'order':r,'trace':str(b)};break
    assert [first_negative[str(j)]['order'] for j in range(3,7)]==[5,6,8,13]
    print(json.dumps({'status':'PASS_SYMBOLIC_ALL_M_STAGE_THREE','scope':'Exact isolated-profile classification, not a full matching-profile result.',
      'symbolic_entry_probabilities':[str(q) for q in probs],
      'unit_numerator':str(s.factor(P)),'nonzero_characteristic':'z^2−tau*z+delta',
      'tau':str(tau),'delta':str(delta),'discriminant':str(discriminant),
      'p_at_2_over_m':str(s.factor((2/m)**2-tau*(2/m)+delta)),
      'independent_direct_queue_and_original_pencil':True,
      'nonreal_pair_integer_m':[3,4,5,6],'positive_real_roots_all_integer_m_ge':7,
      'first_negative_traces':first_negative,'uniform_sharp_scaled_radius_supremum':'sup_(m>=3) m*rho=2; never attained'},indent=2))


if __name__=='__main__':main()
