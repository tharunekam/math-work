#pragma once
// Search disjoint Frobenius input orbits, then replay all six full-field values.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = uint32_t;
using V = uint64_t;
void check(bool b, const char* msg) { if (!b) throw std::runtime_error(msg); }

struct Tower {
    U m, q, mask, h, eta;
    std::vector<U> log, exp;
    Tower(U n, U low) : m(n), q(U(1)<<n), mask(q-1), h(q+1), eta(1),
        log(q,q), exp(2*mask) {
        check(m%2==1,"eta=1 requires odd extension degree");
        U x=1;
        for(U i=0;i<mask;++i) {
            check(x && log[x]==q,"generator cycle");
            log[x]=i;exp[i]=exp[i+mask]=x;
            x<<=1;if(x&q)x^=q|low;
        }
        check(x==1,"generator did not return to one");
    }
    V pack(U a,U b) const {return V(a)|(V(b)<<m);}
    U mul(U x,U y) const {return x&&y?exp[log[x]+log[y]]:0;}
    U div(U x,U y) const {check(y,"division by zero"); return x?exp[log[x]+mask-log[y]]:0;}
    V times(V x,V y) const {
        U a=x&mask,b=x>>m,c=y&mask,d=y>>m, ac=mul(a,c), bd=mul(b,d);
        return pack(ac^mul(eta,bd), mul(a^b,c^d)^ac);
    }
    V power(V x,V k) const {
        V z=1;
        while(k) { if(k&1) z=times(z,x); x=times(x,x); k>>=1; }
        return z;
    }
};
