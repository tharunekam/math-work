// Direct proof certificate search in a quadratic field over a binary field of odd degree.
#include <NTL/GF2EXFactoring.h>
#include <NTL/GF2XFactoring.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <vector>
#include "resultant_terms.hpp"
using namespace NTL;

void must(bool x, const char* m) { if (!x) throw std::runtime_error(m); }

struct Quad { GF2E a,b; };
Quad add(Quad x, Quad y) { return {x.a+y.a,x.b+y.b}; }
Quad product(Quad x, Quad y) {
    GF2E t=x.b*y.b;
    return {x.a*y.a+t,x.a*y.b+x.b*y.a+t};
}
Quad inverse(Quad x) {
    GF2E d=inv(sqr(x.a)+x.a*x.b+sqr(x.b));
    return {(x.a+x.b)*d,x.b*d};
}
Quad power(Quad x,int n) {
    Quad y{to_GF2E(1),to_GF2E(0)};
    while(n){if(n&1)y=product(y,x);x=product(x,x);n>>=1;}
    return y;
}
Quad value(Quad x) {
    if(IsZero(x.a)&&IsZero(x.b))return x;
    return product(power({x.a+x.b,x.b},7),power(inverse(x),9));
}
Quad derivative(Quad x) { return add(value(x),value({x.a+1,x.b})); }
ZZ bits(const GF2X& p) {
    ZZ z(0);
    for(long i=0;i<=deg(p);++i) if(IsOne(coeff(p,i))) SetBit(z,i);
    return z;
}
ZZ packed(Quad x,long m) { return bits(rep(x.a))+(bits(rep(x.b))<<m); }
GF2E binary(unsigned v) {
    GF2X p;
    for(long i=0;v;++i,v>>=1) if(v&1u)SetCoeff(p,i);
    return to_GF2E(p);
}
GF2E random_element(std::mt19937_64& rng,long m) {
    GF2X p; uint64_t word=0;
    for(long i=0;i<m;++i){
        if(!(i%64))word=rng();
        if((word>>(i%64))&1u)SetCoeff(p,i);
    }
    return to_GF2E(p);
}
std::vector<GF2E> roots(GF2EX p,long m) {
    std::vector<GF2E> result;
    if(deg(p)<1)return result;
    MakeMonic(p);
    if(deg(p)==1){result.push_back(ConstTerm(p));return result;}
    GF2EXModulus mod(p);
    GF2EX x,h;SetX(x);h=x;
    for(long j=0;j<m;++j)SqrMod(h,h,mod);
    GF2EX split=GCD(p,h+x);
    if(deg(split)<1)return result;
    vec_GF2E z=FindRoots(split);
    for(long j=0;j<z.length();++j)result.push_back(z[j]);
    return result;
}
bool solution(const GF2E& t,const GF2E& r,long m,Quad& x){
    GF2E p=sqr(t)+t;
    std::array<Quad,10> shifts{};
    shifts[0]={to_GF2E(1),to_GF2E(0)};
    for(int j=1;j<10;++j)shifts[j]=product(shifts[j-1],{to_GF2E(0),p});
    GF2EX real,imag;
    auto term=[&](int l,Quad c) {
        for(int j=0;j<=l;++j)if((j&~l)==0){
            Quad v=product(c,shifts[l-j]);
            SetCoeff(real,j,coeff(real,j)+v.a);SetCoeff(imag,j,coeff(imag,j)+v.b);
        }
    };
    term(9,{r,to_GF2E(1)});
    std::array<int,10> e{};e[1]=2;
    for(int j=2;j<10;++j)e[j]=(e[j-1]^e[j-2])<<1;
    GF2E tp=to_GF2E(1);
    for(int i=0;i<=7;++i){
        for(int j=0;j<=i+2;++j)if((e[i+2]>>j)&1)term(9-j,{tp,to_GF2E(0)});
        tp*=t;
    }
    for(auto y:roots(GCD(real,imag),m)){
        GF2E rhs=y+sqr(t),a=rhs;
        for(long j=1;j<=(m-1)/2;++j){a=sqr(sqr(a))+rhs;}
        if(sqr(a)+a!=rhs)continue;
        x={a,t};
        Quad d=derivative(x);
        if(d.a==r&&IsOne(d.b))return true;
    }
    return false;
}
void emit(long m,const GF2X& mod,Quad out,const std::vector<Quad>& xs,unsigned trial){
    must(xs.size()==3,"missing input pairs");
    std::vector<ZZ> z;
    for(auto x:xs){
        Quad d=derivative(x);
        must(d.a==out.a&&d.b==out.b,"direct rational replay mismatch");
        ZZ v=packed(x,m);
        if(IsOdd(v))--v;
        z.push_back(v);
    }
    std::sort(z.begin(),z.end());
    must(z[0]!=z[1]&&z[1]!=z[2],"repeated witness pair");
    std::cout<<m<<','<<bits(mod)<<','<<packed(out,m)<<','<<z[0]<<','<<z[1]<<','<<z[2]<<','<<trial<<'\n';
}
int main(int argc,char** argv){
    must(argc==2,"supply the odd base degree");
    long m=std::stol(argv[1]);must(m>=5&&(m%2),"unsupported base degree");
    GF2X mod=BuildSparseIrred_GF2X(m);must(IterIrredTest(mod),"invalid modulus");GF2E::init(mod);
    if(m<=9){
        unsigned q=1u<<m;
        std::map<ZZ,std::vector<Quad>> hits;
        for(unsigned v=0;v<q*q;v+=2){
            Quad x{binary(v%q),binary(v/q)},b=derivative(x);
            if(IsZero(b.b))continue;
            auto& xs=hits[packed(b,m)];xs.push_back(x);
            if(xs.size()==3){emit(m,mod,b,xs,0);return 0;}
        }
    }
    std::mt19937_64 rng(401198+m);
    for(unsigned trial=1;trial<=12000;++trial){
        GF2E r=random_element(rng,m),w=sqr(r)+r+1;
        GF2EX p;std::array<GF2E,10> powers{};powers[0]=to_GF2E(1);
        for(int j=1;j<10;++j)powers[j]=powers[j-1]*w;
        for(auto& term:terms)SetCoeff(p,term[0],coeff(p,term[0])+powers[term[1]]);
        std::vector<Quad> xs;
        for(auto t:roots(p,m)){
            if(IsZero(t)||IsOne(t))continue;
            Quad x;
            if(solution(t,r,m,x))xs.push_back(x);
            if(xs.size()==3){emit(m,mod,{r,to_GF2E(1)},xs,trial);return 0;}
        }
    }
    throw std::runtime_error("no certified fiber in this search");
}
