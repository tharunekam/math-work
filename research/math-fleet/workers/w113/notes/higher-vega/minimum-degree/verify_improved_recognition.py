from fractions import Fraction as Q
import json

theta = Q(1,600000)
t = 306*theta
e = 66*theta
A = Q(1,5)+20*e
D = 5*e*A/(Q(1,10)-40*e)
assert Q(2,5)-11*theta-Q(17,50)>Q(1,17)
assert t < Q(1,1000) and (Q(17,50)-t)/(1-t) > Q(1,3)
assert (1+Q(21,100)*306)/(1-t)**2 < 66
assert Q(1,50)-e > Q(120409,6223392)
assert A < Q(203,1000) and D < Q(1,800)
assert Q(1,3)-Q(1,1000)>Q(332,1000)
assert Q(332,5000)>Q(1,16)
assert Q(203,1000)+Q(1,50)+Q(2,20)==Q(323,1000)
assert Q(332,1000)-Q(203,1000)-Q(1,40)==Q(104,1000)
assert Q(208,1000)>A
c=Q(1,800000)
u=24000*c
assert Q(1,50)-c > ((Q(39,100))**2+u*u/3)/8
assert u < Q(39,100)-Q(1,3)
assert 8*c < Q(1,70000) and c+2025*c*c<theta
assert Q(359977,18000000)<Q(1,50)-c
assert Q(7352922972377,368640000000000)<Q(1,50)-c
print(json.dumps(dict(edit_threshold=str(theta),max_removed_mass=str(t),rescaled_deficit=str(e),
                      five_part_upper=str(A),total_missing_upper=str(D),closed_inverse=str(c),
                      max_ambiguous_pair=str(u)),sort_keys=True))
