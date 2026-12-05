// Factor a folded trace-one fibre and a base derivative of a moving exponent q-h.
// The independent verifier needs only the irreducible modulus and six inputs.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <wmmintrin.h>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using Elem = __uint128_t;
using Word = std::uint64_t;
using Poly = std::vector<Elem>;

static Elem carryless(Word a, Word b) {
    const auto p = _mm_clmulepi64_si128(_mm_set_epi64x(0,a), _mm_set_epi64x(0,b), 0);
    Elem value;
    std::memcpy(&value,&p,sizeof(value));
    return value;
}
static std::string hex(Elem a) {
    std::string s;
    do { s.push_back("0123456789abcdef"[a&15]); a>>=4; } while(a);
    std::reverse(s.begin(),s.end());
    return s;
}
struct Field {
    int n;
    Word low;
    Elem mask;
    Elem mul(Elem a, Elem b) const {
        Elem l=carryless(a,b),h=0;
        if(n>64) {
            h=carryless(a>>64,b>>64);
            Elem middle=carryless(Word(a)^Word(a>>64),Word(b)^Word(b>>64))^l^h;
            l^=middle<<64; h^=middle>>64;
        }
        Elem r=l&mask, top=(l>>n)|(h<<(128-n));
        while(top) {
            Elem t=carryless(top,low) ^ (carryless(top>>64,low)<<64);
            r^=t&mask; top=t>>n;
        }
        return r;
    }
    Elem power(Elem a, Elem k) const {
        Elem v=1;
        while(k) { if(k&1)v=mul(v,a); k>>=1; if(k)a=mul(a,a); }
        return v;
    }
    Elem differential(Elem a, int d) const { return power(a,d)^power(a^1,d); }
};
static void trim(Poly& p) { while(!p.empty()&&!p.back())p.pop_back(); }
static Poly monic(const Field& f, Poly p) {
    trim(p);
    if(!p.empty() && p.back()!=1) {
        const Elem a=f.power(p.back(),f.mask-1);
        for(auto& v:p)v=f.mul(v,a);
    }
    return p;
}
static void reduce(const Field& f, Poly& a, const Poly& p) {
    for(int i=int(a.size())-1;i>=int(p.size())-1;--i) {
        const Elem z=a[i]; if(!z)continue;
        for(unsigned j=0;j+1<p.size();++j) {
            if(p[j]==1)a[i-p.size()+1+j]^=z;
            else if(p[j])a[i-p.size()+1+j]^=f.mul(z,p[j]);
        }
    }
    if(a.size()>=p.size())a.resize(p.size()-1);
    trim(a);
}
static Poly gcd(const Field& f, Poly a, Poly b) {
    b=monic(f,b);
    while(!b.empty()) { reduce(f,a,b); a=monic(f,a); std::swap(a,b); }
    return monic(f,a);
}
static Poly square(const Field& f, const Poly& a, const Poly& p) {
    Poly v(2*a.size());
    for(unsigned i=0;i<a.size();++i)v[2*i]=f.mul(a[i],a[i]);
    reduce(f,v,p); return v;
}
static void add(Poly& a,const Poly& b) {
    if(a.size()<b.size())a.resize(b.size());
    for(unsigned i=0;i<b.size();++i)a[i]^=b[i];
    trim(a);
}
static Elem sample(const Field& f,std::mt19937_64& rng) {
    const Elem lo=rng(),hi=rng();
    return ((hi<<64)|lo)&f.mask;
}
static void roots(const Field& f,const Poly& p,std::mt19937_64& rng,std::vector<Elem>& found) {
    if(p.size()<2)return;
    if(p.size()==2) { found.push_back(p[0]); return; }
    for(unsigned attempt=0;attempt<200;++attempt) {
        Poly term{0,sample(f,rng)}, tr=term;
        for(int j=1;j<f.n;++j) { term=square(f,term,p); add(tr,term); }
        Poly part=gcd(f,p,tr);
        if(part.size()<=1 || part.size()==p.size())continue;
        roots(f,part,rng,found);
        {
            add(tr,Poly{1});
            Poly other=gcd(f,p,tr);
            if(other.size()+part.size()!=p.size()+1)throw std::runtime_error("partition");
            roots(f,other,rng,found);
        }
        return;
    }
    throw std::runtime_error("trace splitting exhausted");
}

int main(int argc,char**argv) {
    unsigned m,h;Word low;int budget=argc>1?std::stoi(argv[1]):150;
    while(std::cin>>m>>h>>low){
        if(m<2 || m>=96 || h>511 || h<3)throw std::runtime_error("unsupported case");
        Field f{int(m),low,(Elem(1)<<m)-1};
        const bool mersenne=(h&(h+1))==0;
        const unsigned a=(h-1)/2,idx=mersenne?a:h+1,top=mersenne?a:h;
        Poly A{},B{1};
        for(unsigned k=2;k<=idx;++k) {
            Poly C(A.size()+1);
            for(unsigned i=0;i<A.size();++i)C[i+1]=A[i];
            add(C,B);A=std::move(B);B=std::move(C);
        }
        Poly p0(top+1);
        for(unsigned i=0;i<B.size();++i)p0[top-i]=B[i];
        std::mt19937_64 rng(0xf8892aULL*m+5033*h);
        bool ok=false;
        for(int j=0;j<budget&&!ok;++j){
            Elem base=sample(f,rng),y;
            if(mersenne){
                Elem w=base,tr=w;
                for(unsigned i=1;i<m;++i){w=f.mul(w,w);tr^=w;}
                if(tr!=1)continue;
                y=f.power(f.power(base,f.mask-1),h);
            }else{
                if(base<2)continue;
                const Elem d=(Elem(1)<<m)-h;
                y=f.power(base,d)^f.power(base^1,d);
            }
            if(!y)continue;
            Poly p=p0;p[0]^=y;
            Poly X{0,1},t=X;
            for(unsigned i=0;i<m;++i)t=square(f,t,p);
            add(t,X);Poly rootpoly=gcd(f,p,t);
            if(rootpoly.size()<3)continue;
            std::vector<Elem> ts;roots(f,rootpoly,rng,ts);
            std::vector<Elem> nonsplit;
            for(auto recip:ts){
                if(!recip)continue;
                Elem z=f.power(recip,f.mask-1);
                Elem w=z,tr=z;
                for(unsigned i=1;i<m;++i){w=f.mul(w,w);tr^=w;}
                if(tr==(mersenne?0:1))nonsplit.push_back(z);
            }
            if(nonsplit.size()<2)continue;
            std::cout<<m<<' '<<h<<' '<<low<<' '<<hex(base)<<' '<<hex(y)<<' '<<hex(nonsplit[0])<<' '<<hex(nonsplit[1])<<' '<<j<<std::endl;
            ok=true;
        }
        if(!ok)std::cerr<<m<<' '<<h<<' '<<low<<'\n';
    }
}
