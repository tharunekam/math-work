// Independently replay the two-slice witnesses by binary exponentiation in
// K[u]/(u^2+u+eta). The generator and trace lookups below use actual field elements.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint32_t;
using V=uint64_t;
void require(bool ok,const char* why) { if(!ok) throw std::runtime_error(why); }
struct Field {
    U m,q,a,eta;
    std::vector<U> lg,ex;
    Field(U n,U p):m(n),q(U(1)<<m),a(q-1),lg(q,q),ex(2*a) {
        U t=1;
        for(U i=0;i<a;++i) {
            require(t && lg[t]==q,"short base generator");
            ex[i]=ex[i+a]=t; lg[t]=i;
            t=t<<1; if(t&q)t^=q|p;
        }
        require(t==1,"base cycle incomplete");
        for(eta=1;eta<q;++eta) {
            U tr=0,v=eta;
            for(U k=0;k<m;++k) {tr^=v;v=kprod(v,v);}
            if(tr==1)break;
        }
        require(eta<q,"absolute trace one element missing");
    }
    U kprod(U x,U y) const {return x&&y?ex[lg[x]+lg[y]]:0;}
    V pack(U x,U y) const {return V(x)|(V(y)<<m);}
    V prod(V x,V y) const {
        U l=x&a,h=x>>m,L=y&a,H=y>>m,w=kprod(h,H);
        return pack(kprod(l,L)^kprod(eta,w),kprod(l,H)^kprod(h,L)^w);
    }
    V square(V x) const {
        U l=x&a,h=x>>m,b=kprod(h,h);
        return pack(kprod(l,l)^kprod(eta,b),b);
    }
    V pow(V x,V d) const {
        V y=1;
        for(;d;d>>=1) {if(d&1)y=prod(y,x); x=square(x);}
        return y;
    }
    V inv(V x) const {
        U l=x&a,h=x>>m,n=kprod(l,l)^kprod(l,h)^kprod(eta,kprod(h,h));
        require(n,"inverse of zero");
        U ni=ex[a-lg[n]];
        return pack(kprod(l^h,ni),kprod(h,ni));
    }
};
