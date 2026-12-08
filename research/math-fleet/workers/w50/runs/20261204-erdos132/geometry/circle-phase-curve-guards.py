"""Remove unit-phase curves whose every quadratic root violates a required guard."""
def curve_guard_witness(curve,line,guards,rem):
    a,b,c=(x%curve for x in line);ring=curve.context();one=ring.constant(1);zero=ring.constant(0)
    product=[one,zero]
    if not c:return {'zeroLeadingCoefficient':True}
    used=[]
    for k,h in enumerate(guards):
        u,v=(x%curve for x in rem(line,h))
        # If this individual guard has no common generic quadratic root on the
        # curve, omitting it preserves the sufficiency of a zero-product witness.
        if (a*v*v-b*u*v+c*u*u)%curve:continue
        s,t=product
        pair=[(c*s*u-a*t*v)%curve,(c*(s*v+t*u)-b*t*v)%curve]
        used.append(k)
        if not any(pair):return {'guards':used}
        g=pair[0].gcd(pair[1])
        product=[x//g for x in pair]
    return None
