"""Complex-cutoff replay on a two-event donor/receiver chain.

Compare straight and curved ordered contours, and compare the integrated
fixed-time derivative to the finite difference with the moving endpoint.
"""

import numpy as np
from numpy.polynomial.legendre import leggauss


nodes, weights = leggauss(48)
nodes, weights = (nodes + 1) / 2, weights / 2
outer = nodes[:, None]
inner = outer * nodes[None, :]
ww = outer * weights[:, None] * weights[None, :]


def integral(a, q, warp=0., derivative=False):
    lam = 1/(1-a)
    L = -np.log(q)
    def deform(t):
        return L*(t+1j*warp*np.sin(np.pi*t))
    def jac(t):
        return L*(1+1j*np.pi*warp*np.cos(np.pi*t))
    u,v=deform(inner),deform(outer)
    delta=lam-1
    bu=lam*np.exp(-u)*(-np.expm1(-delta*u))/delta
    bv=lam*np.exp(-v-delta*u)*(-np.expm1(-delta*(v-u)))/delta
    bd=np.exp(-lam*v)
    masks=[a*np.exp(u),a*np.exp(v),np.exp(v)]
    nn=[(1-q*m)/(1-q) for m in masks]
    if derivative:
        factor=sum((1-masks[i])/(1-q)**2 * nn[(i+1)%3] * nn[(i+2)%3] for i in range(3))
    else:
        factor=nn[0]*nn[1]*nn[2]
    return np.sum(ww*jac(inner)*jac(outer)*bu*bv*bd*factor)


if __name__=='__main__':
    worst_contour=worst_deriv=0.
    for a in (.003+.002j,-.013+.007j,.12-.045j):
        for qabs in (.00007,.002,.09):
            for arg in (-.008,.003):
                q=qabs*np.exp(1j*arg)
                val=integral(a,q)
                der=integral(a,q,derivative=True)
                for bend in (-.025,.07):
                    e=abs(integral(a,q,bend)-val)
                    ed=abs(integral(a,q,bend,True)-der)
                    worst_contour=max(worst_contour,e,ed)
                    assert max(e,ed)<3e-12
                h=qabs*1e-4
                # Richardson cancels the leading central-difference error.
                d0=(integral(a,q+h)-integral(a,q-h))/(2*h)
                d1=(integral(a,q+h/2)-integral(a,q-h/2))/h
                err=abs((4*d1-d0)/3-der)
                worst_deriv=max(worst_deriv,err)
                assert err<2e-8
    print(f'18 complex chain cases; 72 contour value/derivative comparisons; max absolute discrepancy {worst_contour:.3g}')
    print(f'18 moving-endpoint derivative comparisons; max absolute discrepancy {worst_deriv:.3g}')
