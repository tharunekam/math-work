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
    std::vector<U> log, exp, canon_shift, orbit_length, omega_shift, genidx, scale;
    std::vector<V> circle;
    Tower(U n, U low) : m(n), q(U(1)<<n), mask(q-1), h(q+1),
        log(q,q), exp(2*mask), canon_shift(q), orbit_length(q), omega_shift(m+1), genidx(q), scale(q), circle(h) {
        check(m>=2 && m<25, "base degree range");
        U x=1;
        for (U k=0; k<mask; ++k) {
            check(x && log[x]==q, "base cycle short");
            exp[k]=exp[k+mask]=x; log[x]=k;
            x <<= 1; if (x&q) x ^= q|low;
        }
        check(x==1, "invalid base polynomial");
        // Trace is F_2-linear: its least nonzero coordinate is the first
        // polynomial-basis element of absolute trace one.
        for(eta=1;eta<q;eta<<=1) {
            U trace=0, y=eta;
            for(U j=0;j<m;++j) {trace^=y; y=mul(y,y);}
            if(trace==1)break;
        }
        check(eta<q,"quadratic extension trace");
        for(U j=0;j<m;++j) omega_shift[j+1]=mul(omega_shift[j],omega_shift[j])^eta;
        check(omega_shift[m]==1,"relative conjugation must add one to omega");
        orbit_length[0]=1;
        for(U smallest=1;smallest<q;++smallest) {
            if(orbit_length[smallest]) continue;
            U orbit[24], length=0, y=smallest;
            do { orbit[length++]=y; y=mul(y,y); } while(y!=smallest);
            for(U j=0;j<length;++j) {
                orbit_length[orbit[j]]=length;
                canon_shift[orbit[j]]=(length-j)%length;
            }
        }
        V generator=0;
        for (U v=0; v<q && !generator; ++v) {
            V z=power(pack(v,1),mask), w=1;
            U k=0;
            do { circle[k++]=w; w=times(w,z); } while(w!=1 && k<h);
            if (k==h && w==1) generator=z;
        }
        check(generator,"no torus generator");
        for (U j=1;j<h;++j) {
            V w=circle[j];
            U a=w&mask, b=w>>m;
            check(b,"nontrivial norm-one element in the base");
            U dir=div(a,b);
            genidx[dir]=j;
            scale[dir]=div(1,b);
            check(scale[dir] && mul(scale[dir],a)==dir && mul(scale[dir],b)==1,
                  "invalid direction decomposition");
        }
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
    U frob(U x,U j) const {
        if(!x) return 0;
        U e=log[x]; return exp[((e<<j)&mask) | (e>>(m-j))];
    }
    V key(V y) const {
        U a=y&mask, b=y>>m, k=canon_shift[b], period=orbit_length[b];
        b=frob(b,k);
        a=frob(a,k)^mul(omega_shift[k],b);
        U best=std::min(a,a^b);
        // Each extra Frobenius power fixing b may further reduce the real
        // coordinate. Relative conjugation accounts for the other m powers.
        for(U j=period;j<m;j+=period) {
            a=frob(a,period)^mul(omega_shift[period],b);
            best=std::min(best,std::min(a,a^b));
        }
        return pack(best,b);
    }
    V align(V x, V d, V target) const {
        V y=power(x,d)^power(x^1,d);
        for(U i=0; i<2*m; ++i) {
            if(y==target) return x&~V(1);
            x=times(x,x); y=times(y,y);
        }
        throw std::runtime_error("collision did not align");
    }
};
