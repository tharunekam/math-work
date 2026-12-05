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
int main(int argc,char**argv) {
    require(argc==5,"usage: replay m polynomial_low torus_generator_trace slice.csv");
    U m=std::stoul(argv[1]), c=std::stoul(argv[3]);
    Field f(m,std::stoul(argv[2],nullptr,0));
    U q=f.q,h=q+1;
    V gen=0;
    for(U t=0;t<q;++t) {
        V z=f.pack(t,c);
        if((f.square(z)^f.prod(c,z)^1)==0) {gen=z;break;}
    }
    require(gen,"no torus element of claimed trace");
    std::vector<V> lift(q/2+1);
    V z=1;
    for(U j=1;j<=h;++j) {
        z=f.prod(z,gen);
        require((z==1)==(j==h),"torus order");
        if(j<=q/2) {
            V x=f.inv(z^1);
            require((x>>m)==1 && f.prod(x,z)==(x^1),"bad lift");
            lift[j]=x&~V(1);
        }
    }
    std::ifstream in(argv[4]); std::string line; std::getline(in,line);
    V checked=0, survivors=0;
    std::vector<U> base_b2(q/2);
    U last_s=0,last_r=0;
    while(std::getline(in,line)) {
        const char *p=line.c_str(),*end=p+line.size();
        auto take=[&]() {
            U v;
            auto [nxt,err]=std::from_chars(p,end,v);
            require(err==std::errc() && (nxt==end || *nxt==','),"bad certificate field");
            p=nxt==end?end:nxt+1; return v;
        };
        U s=take(),r=take();
        require(s>last_s || (s==last_s && r>last_r),"repeated or unordered class");
        if(s!=last_s) {
            for(U x=0;x<q;x+=2) {
                U y=f.pow(x,s)^f.pow(x^1,s);
                base_b2[x/2]=f.kprod(y,y);
            }
        }
        last_s=s;last_r=r;
        if(*p=='s') {++survivors;continue;}
        require(take()==6,"unexpected verdict");
        U key=take();
        std::array<U,3>w{take(),take(),take()};
        require(key<f.a && p==end,"malformed witness");
        std::array<V,3> actual;
        V d=s+V(f.a)*(V((r+h-s)%h)*(q/2)%h);
        require(d%h==r && d%f.a==s,"CRT");
        for(unsigned i=0;i<3;++i) {
            U k=w[i];
            if(k<q) {
                require(k%2==0 && base_b2[k/2]==f.ex[key],"base witness failed");
                actual[i]=k;
            } else {
                require(k>q&&k<=q+q/2,"torus coordinate");
                V x=lift[k-q];
                actual[i]=x;
                // Relative Frobenius sends x to x+1. Its trace is the high coefficient.
                V y=f.pow(x,d);
                U b=y>>m;
                require(f.kprod(b,b)==f.ex[key],"extension witness failed");
            }
        }
        std::sort(actual.begin(),actual.end());
        require(actual[0]<actual[1]&&actual[1]<actual[2],"repeated unordered pair");
        ++checked;
    }
    std::cout<<"verified_six_point_witnesses="<<checked<<" surviving_rows="<<survivors<<'\n';
}
