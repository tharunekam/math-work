"""Exact increment, translated defect, and original matching recurrence checks."""
from math import comb
import json
from sympy import QQ_I

K = QQ_I
one = K.one
zero = K.zero

def frac(a, b):
    return K(a) / K(b)

def shifted(seq, p, d):
    return sum((comb(d, l) * p ** (d-l) * seq[l] for l in range(min(len(seq)-1,d)+1)), zero)

def check(k, m, n, u):
    theta = frac(k,m)
    old = [one]
    old_errors = [zero]
    old_l = [one]
    old_p = old_r = old_h = old_g = old_s = zero
    no_death = one
    count = 0
    for j in range(1,k+1):
        a = frac(n*j,k*(n-k+j))
        x = one-a*u
        hj = frac(j*m,k*(m-j))
        gj = (j-1)*x/(one-frac(j,m))
        bp = frac(n-k+j,n)
        p = bp/(u-theta*bp)
        row = [one]
        errors = [zero]
        z = frac(m*n,k)*u
        no_death *= (one-frac(j,m))/x
        l = []
        for t in range(j):
            col = m-t
            tau = z/(n-k+j)
            l.append((old_l[t]+col*(old_l[t-1] if t else zero)
                      +col*(j-t+1)*tau*(l[t-1] if t else zero))/(col-(j-t)*tau))
        l.append(old_l[-1]+tau*l[-1])
        for d in range(1,j+1):
            y = frac(d,j)
            den = (1-y)*x+y*(one-frac(j,m))
            t = x/den
            row.append(((one-y)*x*(old[d] if d<j else zero)+frac(d,k)*row[-1])/den)
            r = row[1]
            g = r-p
            prev = old_r-p
            errors.append(shifted(row,-p,d)-g**d)
            defect = (prev**d-g**d-d*(prev-g)*g**(d-1)
                      -y*(prev+p)*(prev**(d-1)-g**(d-1)))
            inherited = ((1-y)*shifted(old_errors,old_p-p,d)
                         -y*p*shifted(old_errors,old_p-p,d-1))
            assert errors[d] == t*(inherited+defect)
            count += 1
        s = row[1]-old_r
        assert (one+gj)*s == hj-old_h+old_g*old_s
        assert l[-1] == no_death*sum(comb(j,d)*theta**d*row[d] for d in range(j+1))
        old, old_l, old_errors, old_p, old_h, old_g, old_r, old_s = row,l,errors,p,hj,gj,row[1],s
    return count

if __name__ == '__main__':
    us = [frac(999,1000), K(99,1)/100, K(1,60)/75, K(-9,4)/12]
    instances = [(k,m,n,u) for k in range(2,10) for m,n in
                 [(30*k,k),(100*k*k,k+1),(50*k,2*k),(30*k,30*k)] for u in us]
    total = sum(check(*case) for case in instances)
    print(json.dumps({'arithmetic':'exact Gaussian rationals','ranks':[2,9],
          'board_and_price_cases':len(instances),'pure_power_defect_identities':total,
          'degree_one_increment_identities':sum(k for k,*_ in instances),
          'original_triangle_prefix_reconstructions':sum(k for k,*_ in instances)},indent=2))
