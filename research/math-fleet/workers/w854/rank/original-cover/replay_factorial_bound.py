"""Check the integer bounds in the slope-34 and slope-35 arguments."""
from math import comb, factorial, isqrt, lcm
import json

LIMIT = 1748116320731
ANCHORS = [(28006150079,1217243858,2222), (204778727327,8190661670,2405),
           (555157672301,21351698638,2497), (11092009835083,382482495196,2774),
           (30110134441897,1003670521508,2866)]

def argument(k, m):
    return k*(m+1322164)-20868474

def defect(t):
    return t+t//30-t//2-t//3-t//5

def minimum(k, scale, e, saving=0, error=0):
    # Multiplying by 960 bounds floor(n/960) below by (n-959)/960.
    slope = scale*1266*k-960*e
    constant = scale*1266*(argument(k,0)-959)+960*(saving-error)
    return min(constant, constant+slope*LIMIT)

residues = [defect(t) for t in range(30)]
assert set(residues)=={0,1}
assert all(defect(t)==residues[t%30] for t in range(30000))
multiple, controls = 1, 0
for x in range(1,1921):
    multiple = lcm(multiple,x)
    if x%30 == 0:
        n = x//30
        numerator = factorial(30*n)*factorial(n)
        denominator = factorial(15*n)*factorial(10*n)*factorial(6*n)
        assert numerator%denominator==0 and multiple%(numerator//denominator)==0
        assert comb(30*n,15*n)*comb(15*n,5*n) <= multiple*comb(6*n,n)
        controls += 1
    if x%960 == 0:
        assert multiple >= 1 << (1266*(x//960))
weight = comb(960,480)*comb(480,160)*5**160
assert 2**1266*6**192 <= weight < 2**1267*6**192

top35, top34 = argument(35,LIMIT), argument(34,LIMIT)
assert 0 < argument(34,0) and top35 < 2**46
for endpoint, _, e in ANCHORS:
    assert endpoint**64 <= 2**e
root = isqrt(top34)+1
e = 2929
assert (top34+1)**64 <= 2**e
saving = sum((e-w)*(rank-(ANCHORS[i-1][1] if i else 0))
             for i,(_,rank,w) in enumerate(ANCHORS))
error = 2*root*e
margins = [minimum(35,1,46),minimum(34,64,2866),minimum(34,64,e,saving,error)]
assert margins==[32164384662,1951393602432,1371946163492928]
assert (controls,root,saving,error)==(64,7709474,105310349435416,45162098692)
print(json.dumps({"residues":residues,"factorial_controls":controls,"lcm_controls":[960,1920],
    "block":[960,1266],"maximum_m":LIMIT,"maximum_n":[top35,top34],"sqrt_upper":root,
    "log_weight":e,"five_rank_saving":saving,"prime_power_cost":error,
    "margins_times_960":margins},indent=2))
