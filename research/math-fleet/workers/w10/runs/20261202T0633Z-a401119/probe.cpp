#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
static void require(bool b, const char* msg) { if (!b) throw std::runtime_error(msg); }

static std::vector<u32> prime_divisors(u32 number) {
    std::vector<u32> answer;
    for (u32 t=2; t*t<=number; ++t) if (number%t==0) {
        answer.push_back(t);
        while (number%t==0) number/=t;
    }
    if (number>1) answer.push_back(number);
    return answer;
}

struct Field {
    u32 n,q,M,poly;
    std::vector<u32> logtable, exptable;
    u32 xtime(u32 a) const { a <<= 1; return (a & q) ? a^poly : a; }
    u32 mul(u32 a,u32 b) const {
        u32 c=0;
        while (b) { if (b&1) c^=a; b>>=1; a=xtime(a); }
        return c;
    }
    u32 pow_direct(u32 a,u32 d) const {
        u32 c=1;
        while (d) { if (d&1) c=mul(c,a); a=mul(a,a); d>>=1; }
        return c;
    }
    explicit Field(u32 bits): n(bits),q(1u<<bits),M(q-1),poly(0),logtable(q,M),exptable(M) {
        const auto factors=prime_divisors(M);
        for (poly=q+1;poly<2*q;poly+=2) {
            if (pow_direct(2,M)!=1) continue;
            bool valid=true;
            for (u32 r:factors) if (pow_direct(2,M/r)==1) { valid=false; break; }
            if (valid) break;
        }
        require(poly<2*q,"no primitive polynomial");
        u32 v=1;
        for (u32 i=0;i<M;++i) {
            require(v!=0 && logtable[v]==M,"polynomial did not generate every nonzero field element");
            exptable[i]=v; logtable[v]=i; v=xtime(v);
        }
        require(v==1,"generator did not close");
    }
    u32 power(u32 a,u32 d) const {return a ? exptable[(u64(d)*logtable[a])%M] : 0;}
    u32 derivative(u32 a,u32 d) const {return power(a,d)^power(a^1,d);}
    u32 derivative_direct(u32 a,u32 d) const {return pow_direct(a,d)^pow_direct(a^1,d);}
};

struct FiberTest {
    const Field& f;
    std::vector<unsigned char> pairs;
    std::vector<u32> touched;
    std::array<u32,3> witness{};
    u32 witness_value=0;
    std::array<u32,3> full{};
    explicit FiberTest(const Field& ff): f(ff),pairs(ff.q) {}
    bool at_most_four(u32 d) {
        for (u32 b:touched) pairs[b]=0;
        touched.clear(); full={f.q,0,0};
        for (u32 x=0;x<f.q;x+=2) {
            const u32 b=f.derivative(x,d);
            if (!pairs[b]) touched.push_back(b);
            if (pairs[b]==2) {
                witness_value=b; witness[2]=x;
                unsigned j=0;
                for (u32 y=0;y<x;y+=2) if (f.derivative(y,d)==b) {
                    require(j<2,"bad collision recovery");witness[j++]=y;
                }
                require(j==2,"collision incomplete");
                for (u32 y:witness) require(f.derivative_direct(y,d)==b,"direct witness failure");
                return false;
            }
            --full[pairs[b]]; ++pairs[b]; ++full[pairs[b]];
        }
        require(full[0]+full[1]+full[2]==f.q && full[1]+2*full[2]==f.q/2,"bad histogram");
        return true;
    }
};

static u32 inverse(u32 a,u32 m) {
    std::int64_t oldr=a,r=m,s=1,t=0;
    while (r) {auto k=oldr/r; auto nr=oldr-k*r; oldr=r;r=nr;auto ns=s-k*t;s=t;t=ns;}
    require(oldr==1,"inverse does not exist"); s%=m; if(s<0)s+=m;
    require(u64(a)*s%m==1,"incorrect inverse"); return u32(s);
}
static u32 orbit_min(u32 d,u32 m) {
    u32 v=d, answer=d;
    do { v=(v*2)%m;answer=std::min(answer,v); } while(v!=d);
    return answer;
}
static u32 representative(u32 d,u32 m) {
    return std::min(orbit_min(d,m),orbit_min(inverse(d,m),m));
}
static std::set<u32> viable(const Field& f) {
    FiberTest test(f);std::set<u32> out;
    for (u32 d=1;d<f.M;++d) if (std::gcd(d,f.M)==1 && test.at_most_four(d)) {
        require(test.full[2]>0,"APN permutation monomial in even dimension");out.insert(d);
    }
    for (u32 d:out) require(out.contains((2*d)%f.M) && out.contains(inverse(d,f.M)),"equivalence validation failed");
    return out;
}

int main(int argc,char** argv) {
    const bool full=argc==2 && std::string(argv[1])=="all-residual";
    const Field f8(8), f12(12);
    const auto r8=viable(f8), r12=viable(f12);
    constexpr u32 M=(1u<<24)-1;
    std::map<u32,std::vector<u32>> classes;
    for (u32 a:r12) for (u32 j=0;j<17;++j) {
        u32 b=a+j*4095;
        if (!r8.contains(b%255)) continue;
        for (u32 d=b;d<M;d+=69615) if(std::gcd(d,M)==1)
            classes[representative(d,M)].push_back(d);
    }
    std::size_t total=0;
    for (auto& [rep,ds]:classes) total+=ds.size();
    std::cout<<"dimension8 polynomial "<<f8.poly<<" survivors "<<r8.size()<<"\n"
             <<"dimension12 polynomial "<<f12.poly<<" survivors "<<r12.size()<<"\n"
             <<"all necessary CRT lifts "<<total<<" inverse-Frobenius classes "<<classes.size()<<"\n";
    std::cout.flush();
    const Field f(24);
    std::cout<<"dimension24 polynomial "<<f.poly<<"\n";
    FiberTest test(f);
    const u32 inv=M-1;
    require(test.at_most_four(inv),"inverse baseline failed");
    require(test.full==std::array<u32,3>{f.q/2+1,f.q/2-2,1},"inverse histogram incorrect");
    std::cout<<"inverse baseline "<<inv<<" fibers0/2/4 "<<test.full[0]<<" "<<test.full[1]<<" "<<test.full[2]<<"\n";
    // Selected families: signed binary weights at most four; Niho d=1+j*(2^k-1) with k=6,8,12.
    std::size_t checked=0,retained=0;
    for (const auto& [rep,ds]:classes) {
        bool selected=full;
        for (u32 d:ds) {
            if (std::min(std::popcount(d),std::popcount(M-d))<=4) selected=true;
            for(u32 k:{6u,8u,12u}) if(d%((1u<<k)-1)==1) selected=true;
        }
        if (!selected)continue;
        ++checked;
        if(test.at_most_four(rep)) {
            ++retained;
            std::cout<<"PASS "<<rep<<" "<<ds.size()<<" "<<test.full[0]<<" "<<test.full[1]<<" "<<test.full[2]<<"\n";
        } else {
            std::cout<<"FAIL "<<rep<<" "<<ds.size()<<" "<<test.witness_value;
            for(u32 x:test.witness)std::cout<<" "<<x;
            std::cout<<"\n";
        }
    }
    std::cout<<"tested classes "<<checked<<" exact survivors "<<retained<<" mode "<<(full?"all-residual":"structured")<<"\n";
}
