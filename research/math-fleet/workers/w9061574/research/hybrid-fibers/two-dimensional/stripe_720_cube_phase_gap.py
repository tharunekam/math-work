"""Count a certified gap after retaining all cubic-compatible ordinary residues."""
from fractions import Fraction
from math import gcd

from stripe_720_cell_expanded import main as expanded


def test_band(rows,r,T):
    eligible=[]
    for p,e,a,b,c,g in rows:
        z=(c-r*a)%e
        u,v=3*a,720*b
        factor=gcd(e,gcd(u,v))
        if z%factor==0:
            eligible.append((e//factor,u//factor,v//factor,z//factor))
    internal=[j for j in eligible if T%j[0]==0]
    other=[j for j in eligible if T%j[0]]
    weights={}
    for n,a,b,c in other:
        d=gcd(n,T)
        key=d,a%d,b%d
        if key not in weights:
            weights[key]=[Fraction(0)]*d
        weights[key][c%d]+=Fraction(d,n)
    # Clearing denominators keeps every per-cell union bound integral.
    from math import lcm
    unit=lcm(*(w.denominator for group in weights.values() for w in group))
    integral={key:[int(unit*w) for w in group] for key,group in weights.items()}
    holes=positive=missing=0
    minimum=None
    for u in range(T):
        for v in range(T):
            if any((a*u+b*v-c)%n==0 for n,a,b,c in internal):
                continue
            holes+=1
            hit_bound=sum(tab[(a*u+b*v)%d] for (d,a,b),tab in integral.items())
            if hit_bound<unit:
                positive+=1
                missing+=unit-hit_bound
                minimum=hit_bound if minimum is None else min(minimum,hit_bound)
    return len(eligible),len(internal),holes,positive,Fraction(missing,unit*T*T),Fraction(minimum,unit)


def main():
    saved,rows,_,_=expanded()
    data=saved["read"]("stripe-720-cube-stationary.json")
    assert len(rows)==data["ordinary_phases"]==5038
    bad=[]
    retained=[]
    for row in rows:
        p,e,a,b,c,g=row
        m=-pow(pow(g,c,p),-1,p)%p
        if pow(m,(p-1)//gcd(3,p-1),p)!=1:
            bad.append(p)
        else:
            retained.append(row)
    assert len(bad)==14 and set(bad)==set(data["base_bad"])
    lower=Fraction(0)
    for z in data["ordinary_bands"]:
        count,inside,holes,positive,miss,minimum=test_band(retained,z["r"],z["T"])
        assert (count,inside,holes,positive)==(z["approved"],z["exact"],z["holes"],z["coarse_with_positive_lower"])
        assert str(miss)==z["lower"] and str(minimum)==z["min_mass"]
        lower+=miss/3
    assert str(lower)==data["ordinary_all_stripe_missing_lower"]
    print("Missed by the retained ordinary divisors and cubic identities on the stripe:",lower,"or more")


if __name__=="__main__":
    main()
