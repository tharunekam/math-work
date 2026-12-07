"""Check scalar row combinations in the stable two-active P4 reduction."""
from fractions import Fraction as F
import json

def add(*rows):return tuple(map(sum,zip(*rows)))
def mul(a,r):return tuple(a*x for x in r)
def use(lam,rows):return add(*(mul(F(x),r) for x,r in zip(lam,rows)))

def main():
    # Coordinates a,b,c,h,e,sigma. Each physical premise is nonnegative.
    c5_split=(-2,0,1,-1,5,0)
    pure_degree=(1,F(1,2),-1,F(1,2),F(7,2),0)
    opposing_cover=(0,-1,1,0,1,-1)
    assert use([1,2,1],[c5_split,pure_degree,opposing_cover])==(0,0,0,0,13,-1)

    # For c passive take coordinates a,b,c,e; t=(a+b+c)/3.
    A=(-1,0,1,1);B=(0,-1,1,1);C=(1,1,-2,10)
    assert use([F(1,3),F(1,3)],[A,B])==(F(-1,3),F(-1,3),F(2,3),F(2,3))
    assert use([F(1,3)],[C])==(F(1,3),F(1,3),F(-2,3),F(10,3))
    assert use([1,F(1,3)],[A,C])==(F(-2,3),F(1,3),F(1,3),F(13,3))
    assert use([1,F(2,3)],[B,C])==(F(2,3),F(-1,3),F(-1,3),F(23,3))
    assert use([F(1,2),F(1,2)],[A,B])==(F(-1,2),F(-1,2),1,1)

    bad=F(12)
    vertex_bound=6-F(3,2)
    inside_bound=bad+1+vertex_bound
    nonisolated_bound=bad+1+inside_bound
    assert vertex_bound==F(9,2) and inside_bound==F(35,2) and nonisolated_bound==F(61,2)
    assert 31+bad/2==37
    combined=F(13,6)+F(4,3)+F(37,6)
    assert combined==F(29,3)
    floor_loss=combined*F(10,3)+F(7,4)
    assert floor_loss==F(1223,36) and F(1,64)+floor_loss/7800<F(1,50)
    stationary=F(5,48)
    for t in [F(0),stationary,F(1,6)]:
        x=F(1,3)-2*t
        assert 3*t*x/2-x*x/4==F(1,64)-4*(t-stationary)**2
    print(json.dumps({'active_split_matching_mass_at_most_per_degree_deficit':13,
                      'pure_pentagon_bad_mass_per_degree_deficit':12,
                      'normalized_energy_loss_per_degree_deficit':str(combined),
                      'rounded_extra_energy_per_residue_fraction':str(floor_loss),
                      'floor_sufficient_n_per_residue':7800},sort_keys=True,indent=2))

if __name__=='__main__':main()
