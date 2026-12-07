"""Exact span obstructions for sets with ordered representation cap seven."""
from math import prod

COEFFICIENTS = (80,32,18,16)
# size, diameter, rational-rotation parameters, 20 times the offset
CASES = [
    (50,259,(111,47,31,22),211),
    (51,270,(115,49,32,23),212),
    (52,281,(120,51,33,24),212),
    (53,292,(125,53,35,25),212),
    (54,304,(130,56,36,26),211),
    (55,316,(135,58,38,27),212),
    (56,328,(140,60,39,28),212),
    (56,328,(140,60,39,28),210),
]

def certificate(size, diameter, qs, offset):
    unit = prod(q*q+1 for q in qs)**diameter
    scale = 20*unit
    vectors = [(unit,0) for q in qs]
    penalty = 0
    for h in range(1,diameter+1):
        updated = []
        for q,(x,y) in zip(qs,vectors):
            a,b,d = q*q-1,2*q,q*q+1
            xh,rx = divmod(a*x-b*y,d)
            yh,ry = divmod(b*x+a*y,d)
            assert rx == ry == 0
            updated.append((xh,yh))
        vectors = updated
        w = offset*unit + sum(lam*x for lam,(x,y) in zip(COEFFICIENTS,vectors))
        j = max(0,(w+scale)//(2*scale))
        assert (2*j-1)*scale <= w <= (2*j+1)*scale
        penalty += w*j-scale*j*j
    lower = size**2*scale + offset*unit*size*(size-1) - sum(COEFFICIENTS)*unit*size - 2*penalty
    upper = 6*size**2+7*size-24
    assert lower > upper*scale
    return lower*10**6//scale, upper

if __name__ == "__main__":
    for size,diameter,qs,offset in CASES:
        lower,upper = certificate(size,diameter,qs,offset)
        print(size, diameter, lower, upper)
