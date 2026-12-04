#!/usr/bin/env python3
"""Exact checks of the orbit-boundary separation from affine Baer grids."""
from math import gcd
from itertools import combinations
import json
from verify_projective_moment_barrier import field


def prime_divisors(n):
    ans=[]
    d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:ans.append(n)
    return ans


def singer_cycle(p):
    q,d,field_add,field_mul=field(p)
    v=q*q+q+1
    add=[[field_add(a,b) for b in range(q)] for a in range(q)]
    mul=[[field_mul(a,b) for b in range(q)] for a in range(q)]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    inv=[0]+[next(b for b in range(1,q) if mul[a][b]==1) for a in range(1,q)]
    factors=prime_divisors(v)

    def extension_mul(x,y,c):
        acc=[0]*5
        for i in range(3):
            for j in range(3):acc[i+j]=add[acc[i+j]][mul[x[i]][y[j]]]
        for k in (4,3):
            coeff=acc[k]
            for j in range(3):
                acc[k-3+j]=add[acc[k-3+j]][neg[mul[coeff][c[j]]]]
        return tuple(acc[:3])

    def extension_power(x,e,c):
        result=(1,0,0)
        while e:
            if e&1:result=extension_mul(result,x,c)
            x=extension_mul(x,x,c)
            e//=2
        return result

    coefficient_witness=None
    for c2 in range(q):
        if coefficient_witness:break
        for c1 in range(q):
            if coefficient_witness:break
            for c0 in range(1,q):
                c=(c0,c1,c2)
                if any(add[add[add[mul[mul[x][x]][x]][mul[c2][mul[x][x]]]][mul[c1][x]]][c0]==0 for x in range(q)):
                    continue
                # A cubic with no root over the base field is irreducible.
                norm=extension_power((0,1,0),v,c)
                assert norm[0] and norm[1:]==(0,0)
                if any(extension_power((0,1,0),v//f,c)[1:]==(0,0) for f in factors):
                    continue
                coefficient_witness=c
                break
    assert coefficient_witness
    c=coefficient_witness

    def normalize(point):
        z=next(x for x in point if x)
        return tuple(mul[x][inv[z]] for x in point)

    orbit=[]
    current=(1,0,0)
    for _ in range(v):
        orbit.append(normalize(current))
        current=extension_mul(current,(0,1,0),c)
    assert normalize(current)==orbit[0]
    assert len(set(orbit))==v
    return q,d,c,normalize,orbit


def main():
    reports=[]
    classical_subplanes=[]
    total_generator_checks=total_interval_checks=total_piece_checks=total_nonunit_checks=0
    for p in (3,5,7):
        q,d,c,normalize,orbit=singer_cycle(p)
        v=len(orbit)
        index={point:i for i,point in enumerate(orbit)}
        units=[u for u in range(1,v) if gcd(u,v)==1]
        # Exercise a nontrivial stabilizer, rather than testing only generic
        # Baer planes whose stabilizers can be trivial.
        A_size=q+p+1
        B_index=q-p+1
        classical=set(range(0,v,B_index))
        assert len(classical)==A_size
        _,_,add_op,mul_op=field(p)
        def negate(x):return (-x)%p+p*((-(x//p))%p)
        def subtract(x,y):return add_op(x,negate(y))
        def cross(x,y):
            return normalize((subtract(mul_op(x[1],y[2]),mul_op(x[2],y[1])),
                              subtract(mul_op(x[2],y[0]),mul_op(x[0],y[2])),
                              subtract(mul_op(x[0],y[1]),mul_op(x[1],y[0]))))
        classical_points={orbit[j] for j in classical}
        classical_lines={cross(x,y) for x,y in combinations(classical_points,2)}
        assert len(classical_lines)==A_size
        for line in classical_lines:
            assert sum(add_op(add_op(mul_op(line[0],x[0]),mul_op(line[1],x[1])),mul_op(line[2],x[2]))==0
                       for x in classical_points)==p+1
        assert all(cross(x,y) in classical_points for x,y in combinations(classical_lines,2))
        for offset in range(v):
            assert len(classical&{(x+offset)%v for x in classical})==(A_size if offset%B_index==0 else 0)
        classical_subplanes.append({'q':q,'points_and_lines':A_size,'line_size':p+1,
                                    'orbit_indices':'multiples of '+str(B_index),
                                    'nontrivial_stabilizer_order':A_size,'stabilizer_index':B_index,
                                    'joins_and_meets_verified':True})
        T={index[normalize((a,b,0))] for a in range(p) for b in range(p) if a or b}
        assert len(T)==p+1
        for m in range(1,p//2+1):
            pieces=[{index[normalize((x,y+p*b,1))] for x in range(p) for y in range(p)}
                    for b in range(m)]
            closures=[A|T for A in pieces]
            assert all(len(A)==q and not A&T for A in pieces)
            assert all(closures[i]&closures[j]==T for i in range(m) for j in range(i))
            P=set().union(*pieces)
            L=m*q
            assert len(P)==L
            M=p+2 if m==1 else q+(m*m-1)*(p+2)
            A_size=q+p+1
            B_index=q-p+1
            assert v==A_size*B_index
            exceptional_exponents=[[([0] if i==j else []) for j in range(m)] for i in range(m)]
            exceptional_count_bound=(L+B_index-2)//B_index
            difference_pair_bound=m*m*((L-1)*(p+2)+q*exceptional_count_bound)
            max_one_step_overlap=-1
            max_equal_pairs=0
            max_nonunit_overlap=-1
            max_nonunit_equal_pairs=0
            max_interval_overlap=-1
            witness=None
            for offset in range(1,v):
                if gcd(offset,v)==1:continue
                total_nonunit_checks+=1
                shifted={(x+offset)%v for x in P}
                overlap=len(P&shifted)
                # A non-generator may preserve a single Baer subplane.
                assert overlap<=(q if m==1 else M)
                max_nonunit_overlap=max(max_nonunit_overlap,overlap)
                equal_pairs=0
                for i,B in enumerate(closures):
                    shifted_B={(x+offset)%v for x in B}
                    for j,C in enumerate(closures):
                        total_piece_checks+=1
                        if shifted_B==C:
                            equal_pairs+=1
                            exceptional_exponents[i][j].append(offset)
                        else:assert len(shifted_B&C)<=p+2
                assert equal_pairs<=1
                max_nonunit_equal_pairs=max(max_nonunit_equal_pairs,equal_pairs)
            for u in units:
                total_generator_checks+=1
                shifted={(x+u)%v for x in P}
                overlap=len(P&shifted)
                assert overlap<=M
                max_one_step_overlap=max(max_one_step_overlap,overlap)
                equal_pairs=0
                for i,B in enumerate(closures):
                    shifted_B={(x+u)%v for x in B}
                    for j,C in enumerate(closures):
                        total_piece_checks+=1
                        if shifted_B==C:
                            equal_pairs+=1
                            exceptional_exponents[i][j].append(u)
                        else:
                            assert len(shifted_B&C)<=p+2
                assert equal_pairs<=1
                if m==1:assert equal_pairs==0
                max_equal_pairs=max(max_equal_pairs,equal_pairs)

                ordered=[int((u*j)%v in P) for j in range(v)]
                count=sum(ordered[:L])
                for start in range(v):
                    total_interval_checks+=1
                    distance=2*(L-count)
                    assert distance>=L-M-1
                    # T=m in the many-shift bound.  For m=1 only the one
                    # generator step is used, so its stronger M is valid.
                    if 2*count>m:
                        assert (2*count-m)**2*(m+1)<=4*L*(L+m*M)
                    assert count*(count-1)//2<=difference_pair_bound
                    if count>max_interval_overlap:
                        max_interval_overlap=count
                        witness={'generator_exponent':u,'starting_orbit_index':u*start%v}
                    count+=ordered[(start+L)%v]-ordered[start]
                assert count==sum(ordered[:L])
            stabilizer_report=[]
            for i in range(m):
                stabilizer_order=len(exceptional_exponents[i][i])
                assert A_size%stabilizer_order==0
                stabilizer_index=v//stabilizer_order
                assert v%stabilizer_order==0 and stabilizer_index%B_index==0
                targets=[]
                for j in range(m):
                    shifts=sorted(exceptional_exponents[i][j])
                    if shifts:
                        assert len(shifts)==stabilizer_order
                        assert set(shifts)=={(shifts[0]+h*stabilizer_index)%v for h in range(stabilizer_order)}
                    targets.append({'target_piece':j,'exponents':shifts})
                stabilizer_report.append({'source_piece':i,'order':stabilizer_order,
                                          'index':stabilizer_index,'targets':targets})
            reports.append({'q':q,'s':p,'m':m,'v':v,'point_count':L,
                            'quadratic_nonsquare_d':d,'irreducible_cubic_coefficients_c0_c1_c2':c,
                            'units_checked':len(units),'interval_starts_per_unit':v,
                            'baer_overlap_bound_M':M,'maximum_actual_one_step_overlap':max_one_step_overlap,
                            'maximum_equal_subplane_pairs':max_equal_pairs,
                            'nonunit_powers_checked':v-1-len(units),
                            'maximum_nonunit_overlap':max_nonunit_overlap,
                            'maximum_nonunit_equal_subplane_pairs':max_nonunit_equal_pairs,
                            'proved_symmetric_difference_lower_bound':L-M-1,
                            'many_shift_parameter_T':m,
                            'many_shift_bound_squared_inequality_checked':True,
                            'exceptional_differences_per_piece_pair_bound':exceptional_count_bound,
                            'positive_difference_pair_bound':difference_pair_bound,
                            'stabilizers_and_exceptional_cosets':stabilizer_report,
                            'minimum_actual_same_size_interval_symmetric_difference':2*(L-max_interval_overlap),
                            'maximum_actual_interval_overlap':max_interval_overlap,
                            'closest_interval_witness':witness})
    print(json.dumps({'status':'PASS','arithmetic':'exact finite-field, integer, and set arithmetic only',
                     'scope':'The six specified subfield grids; one verified Singer cycle for each q=9,25,49, every unit power, every interval start.',
                     'generator_checks':total_generator_checks,'interval_checks':total_interval_checks,
                     'nonunit_power_checks':total_nonunit_checks,
                     'baer_piece_pair_checks':total_piece_checks,'reports':reports,
                     'classical_baer_subplane_stabilizer_checks':classical_subplanes,
                     'limitation':'The checks support the stated orbit/grid separation. They do not prove a Singer-window higher-moment bound or an Erdos-30 lower bound.'},indent=2))


if __name__=='__main__':
    main()
