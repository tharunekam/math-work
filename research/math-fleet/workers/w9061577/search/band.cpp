// Exact discriminant search in a disjoint rectangle of |a+b+1| and |2c+1|.
// Build: g++ -O3 -std=c++17 band.cpp -lgmpxx -lgmp -o band
// Run:   ./band n lowJ highJ lowZ highZ [segmentSize]
//        ./band --height n minHeight maxHeight [lowJ highJ [segmentSize]]
//        ./band --total n minAbsTotal maxAbsTotal excludedHeight [lowJ highJ [segmentSize]]
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <gmpxx.h>
using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = __uint128_t;
using i128 = __int128_t;
using Roots = std::vector<u64>;
using Poly = std::vector<u64>;
using CubicResidue = std::array<u64,3>;

static u64 modulo(i128 x,u64 m){
    i128 r=x%static_cast<i128>(m);
    return static_cast<u64>(r<0?r+m:r);
}
static u64 inverse(u64 a,u64 m){
    i128 s=1,t=0;u64 x=a,y=m;
    while(y){const u64 q=x/y,r=x%y;x=y;y=r;const i128 w=s-static_cast<i128>(q)*t;s=t;t=w;}
    if(x!=1)throw std::runtime_error("nonunit in inverse");
    return modulo(s,m);
}
static u64 mulmod(u64 a,u64 b,u64 p){
    if(p<=4000000000ULL)return a*b%p;
    return static_cast<u128>(a)*b%p;
}
static void trim(Poly& f){while(!f.empty()&&!f.back())f.pop_back();}
static Poly polyGcd(Poly a,Poly b,u64 p){
    trim(a);trim(b);
    while(!b.empty()){
        const u64 inv=inverse(b.back(),p);
        while(a.size()>=b.size()){
            const std::size_t s=a.size()-b.size();
            const u64 q=mulmod(a.back(),inv,p);
            for(std::size_t i=0;i<b.size();i++)a[i+s]=(a[i+s]+p-mulmod(q,b[i],p))%p;
            trim(a);
        }
        a.swap(b);
    }
    if(!a.empty()){const u64 inv=inverse(a.back(),p);for(auto& v:a)v=mulmod(v,inv,p);}
    return a;
}
// Montgomery coordinates eliminate variable-divisor divisions inside the cubic-power loop.
// Every supported p is < 10^12; even a sum of three products is < 2^64*p.
struct CubicField {
    const u64 p;
    u64 negativeInverse,one,rSquared,constant;
    CubicField(u64 modulus,u64 target):p(modulus){
        u64 inv=1;
        for(int i=0;i<6;i++)inv*=2-p*inv;
        negativeInverse=0-inv;
        one=(static_cast<u128>(1)<<64)%p;
        rSquared=static_cast<u128>(one)*one%p;
        constant=encode(target%p);
    }
    inline u64 reduce(u128 t)const{
        const u64 m=static_cast<u64>(t)*negativeInverse;
        const u64 r=static_cast<u64>((t+static_cast<u128>(m)*p)>>64);
        return r>=p?r-p:r;
    }
    inline u64 encode(u64 x)const{return reduce(static_cast<u128>(x)*rSquared);}
    inline u64 add(u64 x,u64 y)const{const u64 z=x+y;return z>=p?z-p:z;}
    inline CubicResidue times(const CubicResidue& a,const CubicResidue& b)const{
        const auto w=[](u64 x,u64 y){return static_cast<u128>(x)*y;};
        const u64 m3=reduce(w(a[1],b[2])+w(a[2],b[1])),m4=reduce(w(a[2],b[2]));
        return {reduce(w(a[0],b[0])+w(constant,m3)),
                add(reduce(w(a[0],b[1])+w(a[1],b[0])+w(constant,m4)),m3),
                add(reduce(w(a[0],b[2])+w(a[1],b[1])+w(a[2],b[0])),m4)};
    }
    CubicResidue power(u64 shift,u64 k)const{
        CubicResidue a{encode(shift),one,0},b{one,0,0};
        while(k){if(k&1)b=times(a,b);k>>=1;if(k)a=times(a,a);}
        for(auto& x:b)x=reduce(x);
        return b;
    }
};
static Roots primeRoots(u64 p,u64 target){
    const u64 N=target%p;
    if(p<=31){Roots r;for(u64 z=0;z<p;z++)if(modulo(static_cast<i128>(z)*z*z-z-N,p)==0)r.push_back(z);return r;}
    const Poly f{(p-N)%p,p-1,0,1};
    const CubicField field(p,N);
    auto xp=field.power(0,p);xp[1]=(xp[1]+p-1)%p;
    Poly rem=polyGcd(f,Poly(xp.begin(),xp.end()),p);
    if(rem.size()<2)return {};
    Roots result;
    for(u64 shift=0;rem.size()>2&&shift<p;shift++){
        auto test=field.power(shift,(p-1)/2);test[0]=(test[0]+p-1)%p;
        Poly h=polyGcd(rem,Poly(test.begin(),test.end()),p);
        if(h.size()<2||h.size()==rem.size())continue;
        Poly q(rem.size()-h.size()+1),a=rem;
        for(int i=static_cast<int>(q.size())-1;i>=0;i--){
            q[i]=a[i+h.size()-1];
            for(std::size_t j=0;j<h.size();j++)a[i+j]=(a[i+j]+p-mulmod(q[i],h[j],p))%p;
        }
        const Poly& line=h.size()==2?h:q;result.push_back((p-line[0])%p);
        rem=h.size()==2?q:h;
    }
    if(rem.size()!=2)throw std::runtime_error("cubic split failed");
    result.push_back((p-rem[0])%p);
    for(const auto z:result)if(modulo(static_cast<i128>(z)*z*z-z-target,p))throw std::runtime_error("prime root mismatch");
    return result;
}
static i128 oddCubic(i128 x){return x*x*x-x;}
// Floating point suggests a start only; both final neighboring inequalities are exact.
static u64 floorCubic(i128 t){
    if(t<0)return 0;
    u64 x=std::max<u64>(1,static_cast<u64>(std::cbrt(static_cast<double>(t))));
    while(oddCubic(x)>t)--x;
    while(oddCubic(x+1)<=t)++x;
    return x;
}
static u128 isqrt(u128 x){
    if(x<2)return x;
    const u64 h=static_cast<u64>(x>>64),l=static_cast<u64>(x);
    const unsigned bits=h?128-__builtin_clzll(h):64-__builtin_clzll(l);
    u128 y=static_cast<u128>(1)<<((bits+1)/2);
    for(;;){const u128 t=(y+x/y)/2;if(t>=y)return y;y=t;}
}
struct Factor{u64 p,pk;};
struct FactorLink{Factor factor;std::uint32_t next;};
struct Counts{u64 j=0,withRoots=0,oddZ=0,exact=0,square=0,witnesses=0;};
struct Search{
    const u64 n,N,lowZ,highZ;
    const bool heightMode;
    const u64 excludedHeight;
    Counts counts;
    i64 positiveEnd=0,negativeStart=0;
    std::unordered_map<u64,Roots> cache;
    std::vector<u64> goodPrimes,badPrimes;
    std::vector<Roots> smallRoots;
    static constexpr std::array<u64,16> sieveP{5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
    std::array<std::vector<unsigned char>,16> squareMask;
    static constexpr std::size_t wheelPrimes=6;
    std::array<std::array<std::vector<u64>,wheelPrimes>,4> wheel;
    Search(u64 n_,u64 jHi,u64 zLo,u64 zHi,bool height,u64 excluded=0):
        n(n_),N(24*n),lowZ(zLo),highZ(zHi),heightMode(height),excludedHeight(excluded){
        auto cubic=[](i64 x){return static_cast<i128>(x)*x*x-x;};
        while(cubic(positiveEnd+1)<=N)positiveEnd++;
        negativeStart=cubic(positiveEnd)==N?(N?positiveEnd:-1):positiveEnd+1;
        const u64 s=static_cast<u64>(isqrt(jHi));std::vector<bool> composite(s+1);
        smallRoots.resize(s+1);
        for(u64 p=2;p<=s;p++)if(!composite[p]){
            smallRoots[p]=primeRoots(p,N);
            (smallRoots[p].empty()?badPrimes:goodPrimes).push_back(p);
            for(u64 k=p*p;k<=s;k+=p)composite[k]=true;
        }
        for(std::size_t i=0;i<sieveP.size();i++){
            const u64 p=sieveP[i];auto& mask=squareMask[i];mask.resize(p*p);
            std::vector<bool> sq(p);for(u64 t=0;t<p;t++)sq[t*t%p]=true;
            for(u64 j=0;j<p;j++)for(u64 z=0;z<p;z++){
                const i128 A=static_cast<i128>(N)-2*static_cast<i128>(j)*(static_cast<i128>(j)*j-1);
                mask[j*p+z]=j==0||sq[modulo((A-static_cast<i128>(z)*z*z+z)*6*j,p)];
            }
            if(i<wheelPrimes){
                for(unsigned type=0;type<4;type++){
                    auto& bits=wheel[type][i];bits.resize(p*p);
                    const i64 factor=(type&1?-1:1)*(type&2?2:1);
                    for(u64 j=0;j<p;j++){
                        const u64 step=modulo(static_cast<i128>(factor)*j,p);
                        for(u64 z=0;z<p;z++){
                            u64 pattern=0,res=z;
                            for(unsigned bit=0;bit<64;bit++){
                                if(mask[j*p+res])pattern|=static_cast<u64>(1)<<bit;
                                res+=step;if(res>=p)res-=p;
                            }
                            bits[j*p+z]=pattern;
                        }
                    }
                }
            }
        }
    }
    const Roots& base(u64 p){
        if(p<smallRoots.size())return smallRoots[p];
        auto it=cache.find(p);
        if(it==cache.end())it=cache.emplace(p,primeRoots(p,N)).first;
        return it->second;
    }
    Roots lift(Factor f){
        Roots roots=base(f.p);u64 m=f.p;
        while(m<f.pk){
            const u64 p=f.p;Roots next;
            for(const u64 t:roots){
                const i128 T=t,poly=T*T*T-T-N;
                if(poly%static_cast<i128>(m))throw std::runtime_error("bad Hensel input");
                const u64 A=modulo(poly/static_cast<i128>(m),p),D=modulo(3*T*T-1,p);
                if(D){const u64 k=mulmod((p-A)%p,inverse(D,p),p);next.push_back(t+m*k);}
                else if(!A)for(u64 k=0;k<p;k++)next.push_back(t+m*k);
            }
            roots.swap(next);m*=p;
        }
        return roots;
    }
    using MaskPointers=std::array<const unsigned char*,sieveP.size()>;
    template<std::size_t I=0>
    inline void bindMasks(i64 j,MaskPointers& masks)const{
        constexpr i64 p=sieveP[I];
        const i64 k=j%p;
        masks[I]=squareMask[I].data()+(k<0?k+p:k)*p;
        if constexpr(I+1<sieveP.size())bindMasks<I+1>(j,masks);
    }
    using WheelPointers=std::array<const u64*,wheelPrimes>;
    template<std::size_t I=0>
    inline void bindWheel(i64 j,unsigned type,WheelPointers& pointers)const{
        constexpr i64 p=sieveP[I];
        const i64 k=j%p;
        pointers[I]=wheel[type][I].data()+(k<0?k+p:k)*p;
        if constexpr(I+1<wheelPrimes)bindWheel<I+1>(j,type,pointers);
    }
    template<std::size_t I=0>
    static inline u64 wheelBits(i64 z,const WheelPointers& pointers){
        constexpr i64 p=sieveP[I];
        const i64 k=z%p;
        const u64 mask=pointers[I][k<0?k+p:k];
        if constexpr(I+1<wheelPrimes)return mask&wheelBits<I+1>(z,pointers);
        return mask;
    }
    template<std::size_t I=0>
    static inline bool passes(i64 z,const MaskPointers& masks){
        constexpr i64 p=sieveP[I];
        const i64 k=z%p;
        if(!masks[I][k<0?k+p:k])return false;
        if constexpr(I+1<sieveP.size())return passes<I+1>(z,masks);
        return true;
    }
    void scanJ(u64 s,const Roots& roots){
        if(roots.empty())return;
        counts.withRoots++;
        for(int sign:{-1,1}){
            const i64 j=sign*static_cast<i64>(s);
            MaskPointers masks;
            bindMasks(j,masks);
            WheelPointers wheelRows;
            bool wheelBound=false;
            std::array<std::pair<i64,i64>,2> windows{};
            unsigned nWindows=0;
            if(excludedHeight){
                // X=|total|+2s and X^3-X=2s(s^2-1)-sign*N+6s*(maxHeight-s)^2.
                const i128 a=s,rmin=static_cast<i128>(excludedHeight)+1-a;
                const i128 first=2*a*(a*a-1)-sign*static_cast<i128>(N)+6*a*rmin*rmin;
                const u64 xLo=std::max(lowZ+2*s,first<=0?u64(1):floorCubic(first-1)+1);
                const u64 xHi=highZ+2*s;
                if(xLo>xHi)continue;
                const i64 l=static_cast<i64>(xLo),h=static_cast<i64>(xHi);
                windows[nWindows++]=sign>0?std::make_pair(-h,-l):std::make_pair(l,h);
            }else if(heightMode){
                // r=(Z+Y)/2=Z-s for Z>=Y>=X>0 absolute odd coordinates.
                const u64 rlo=lowZ>s?lowZ-s:0,rhi=highZ-s;
                const i128 S=s,constant=2*S*(S*S-1)-sign*static_cast<i128>(N);
                const i128 fLo=constant+6*S*rlo*rlo,fHi=constant+6*S*rhi*rhi;
                if(fHi<0)continue;
                u64 xLo=fLo<=0?1:floorCubic(fLo-1)+1;
                const u64 xHi=std::min(floorCubic(fHi),highZ-2*s);
                // X<=r-s and t=X/s<=7.69 imply
                // t^3-6(t+1)^2-2 <= -1/4 (check its two endpoints and derivative).
                if(S*S*S>4*static_cast<i128>(N)+8*S)xLo=std::max(xLo,769*s/100+1);
                if(xLo>xHi)continue;
                const i64 l=static_cast<i64>(xLo),h=static_cast<i64>(xHi);
                windows[nWindows++]=sign>0?std::make_pair(-h,-l):std::make_pair(l,h);
            }else{
                for(int zsign:{-1,1}){
                    i64 lo=zsign>0?static_cast<i64>(lowZ):-static_cast<i64>(highZ);
                    i64 hi=zsign>0?static_cast<i64>(highZ):-static_cast<i64>(lowZ);
                    if(sign>0)hi=std::min(hi,positiveEnd);else lo=std::max(lo,negativeStart);
                    if(lo<=hi)windows[nWindows++]={lo,hi};
                }
            }
            for(unsigned w=0;w<nWindows;w++){
                const auto [lo,hi]=windows[w];
                for(u64 zroot:roots){
                    if(!(s&1)&&!(zroot&1))continue;
                    const i64 step=static_cast<i64>((s&1)?2*s:s);
                    i64 z=lo+static_cast<i64>(modulo(static_cast<i128>(zroot)-lo,s));
                    if(z%2==0)z+=static_cast<i64>(s);
                    auto exactCheck=[&](i64 z){
                        counts.exact++;
                        const i128 Z=z,J=j,T=static_cast<i128>(N)-Z*Z*Z+Z;
                        const i128 num=T-2*J*(J*J-1),den=6*J;
                        if(num%den)return;
                        const i128 q=num/den;
                        if(q<0||q%4!=((s&1)?0:1))return;
                        counts.square++;
                        const u128 r=isqrt(q);if(r*r!=static_cast<u128>(q))return;
                        const i128 R=r;
                        if(excludedHeight){
                            const i128 X=Z<0?-Z:Z,total=2*J+Z,absTotal=total<0?-total:total;
                            if(R<static_cast<i128>(s)+X||R+s<=excludedHeight||absTotal<lowZ||absTotal>highZ)return;
                        }else if(heightMode){
                            const i128 X=Z<0?-Z:Z,maxHeight=R+s;
                            if(R<static_cast<i128>(s)+X||maxHeight<lowZ||maxHeight>highZ)return;
                        }
                        const i64 a=static_cast<i64>((J+R-1)/2),b=static_cast<i64>((J-R-1)/2),c=(z-1)/2;
                        auto P=[](i64 v){mpz_class x(std::to_string(v));return mpz_class(x*(x+1)*(2*x+1)/6);};
                        if(P(a)+P(b)+P(c)!=mpz_class(std::to_string(n)))throw std::runtime_error("incorrect recovered triple");
                        std::array<i64,3> tuple{a,b,c};std::sort(tuple.begin(),tuple.end());
                        std::cout<<"witness "<<tuple[0]<<" "<<tuple[1]<<" "<<tuple[2]<<" j="<<j<<" z="<<z<<"\n"<<std::flush;counts.witnesses++;
                    };
                    if(!wheelBound&&z<=hi-63*step){
                        bindWheel(j,(sign<0?1U:0U)+(s%2?2U:0U),wheelRows);
                        wheelBound=true;
                    }
                    for(;z<=hi-63*step;z+=64*step){
                        counts.oddZ+=64;
                        u64 keep=wheelBits(z,wheelRows);
                        while(keep){
                            const unsigned bit=__builtin_ctzll(keep);
                            const i64 v=z+static_cast<i64>(bit)*step;
                            if(passes<wheelPrimes>(v,masks))exactCheck(v);
                            keep&=keep-1;
                        }
                    }
                    for(;z<=hi;z+=step){
                        counts.oddZ++;
                        if(passes(z,masks))exactCheck(z);
                    }
                }
            }
        }
    }
    void segment(u64 lo,u64 hi){
        counts.j+=hi-lo+1;
        std::vector<u64> remaining(hi-lo+1);
        std::iota(remaining.begin(),remaining.end(),lo);
        constexpr std::uint32_t none=UINT32_MAX;
        std::vector<std::uint32_t> head(remaining.size(),none);
        std::vector<FactorLink> links;links.reserve(remaining.size());
        // Discard every locally impossible modulus before building any factor list.
        for(u64 p:badPrimes){
            if(p*p>hi)break;
            for(u64 i=(p-lo%p)%p;i<remaining.size();i+=p)remaining[i]=0;
        }
        for(u64 p:goodPrimes){
            if(p*p>hi)break;
            for(u64 i=(p-lo%p)%p;i<remaining.size();i+=p){
                auto& m=remaining[i];if(!m)continue;
                u64 pk=1;while(m%p==0){m/=p;pk*=p;}
                links.push_back({{p,pk},head[i]});
                head[i]=static_cast<std::uint32_t>(links.size()-1);
            }
        }
        for(std::size_t i=0;i<remaining.size();i++){
            if(!remaining[i])continue;
            u64 d=remaining[i];
            Roots all=d==1?Roots{0}:base(d);
            if(all.empty())continue;
            for(std::uint32_t pos=head[i];pos!=none;pos=links[pos].next){
                const Factor f=links[pos].factor;Roots lifted;
                const Roots& roots=f.pk==f.p?base(f.p):(lifted=lift(f));
                if(roots.empty()){all.clear();break;}
                if(d==1){all=roots;d=f.pk;continue;}
                const u64 inv=inverse(d%f.pk,f.pk);
                if(roots.size()==1){
                    for(u64& a:all)a+=d*mulmod(modulo(static_cast<i128>(roots[0])-a,f.pk),inv,f.pk);
                }else{
                    Roots next;next.reserve(all.size()*roots.size());
                    for(u64 a:all)for(u64 b:roots){
                        const u64 k=mulmod(modulo(static_cast<i128>(b)-a,f.pk),inv,f.pk);
                        next.push_back(a+d*k);
                    }
                    all.swap(next);
                }
                d*=f.pk;
            }
            if(!all.empty()&&d!=lo+i)throw std::runtime_error("incomplete modulus");
            scanJ(lo+i,all);
        }
        if(cache.size()>1000000)cache.clear();
    }
};
int main(int argc,char**argv){
    const bool height=argc>1&&std::string(argv[1])=="--height";
    const bool total=argc>1&&std::string(argv[1])=="--total";
    if((height&&argc!=5&&argc!=7&&argc!=8)||(total&&argc!=6&&argc!=8&&argc!=9)||
       (!height&&!total&&argc!=6&&argc!=7)){
        std::cerr<<"band n jLo jHi zLo zHi [segmentSize]\n"
          <<"band --height n minHeight maxHeight [jLo jHi [segmentSize]]\n"
          <<"band --total n minAbsTotal maxAbsTotal excludedHeight [jLo jHi [segmentSize]]\n";return 2;
    }
    u64 n,jLo,jHi,zLo,zHi,chunk=65536,excluded=0;
    if(total){
        n=std::stoull(argv[2]);zLo=std::stoull(argv[3]);zHi=std::stoull(argv[4]);excluded=std::stoull(argv[5]);
        if(n>100000000||zLo<2||zLo>zHi||zHi>1000000000000ULL||excluded>1000000000000ULL)return 2;
        const i128 L=zLo,B=zHi,H=excluded,N=24*static_cast<i128>(n);
        if(L*L*L-9*L<=9*N||2*H<=3*B){
            std::cerr<<"total window must satisfy L^3-9L>9N and 2*excludedHeight>3B\n";return 2;
        }
        // 4C >= a*(H_actual+T)*(H_actual-T-2a), with a<=T/4.
        const i128 bound=(B*B*B+N)/(3*H*(2*H-3*B));
        const u64 cap=static_cast<u64>(std::min<i128>(B/4,bound));
        if(!cap&&argc==6){
            std::cout<<"total "<<n<<" 1 0 "<<zLo<<" "<<zHi<<" excludedHeight="<<excluded
                <<" unsignedJ=0 withRoots=0 oddZ=0 exact=0 squares=0 witnesses=0\n";return 0;
        }
        jLo=argc>=8?std::stoull(argv[6]):1;jHi=argc>=8?std::stoull(argv[7]):cap;
        if(!jLo||jHi<jLo||jHi>cap)return 2;
        if(argc==9)chunk=std::stoull(argv[8]);
    }else if(height){
        n=std::stoull(argv[2]);zLo=std::stoull(argv[3]);zHi=std::stoull(argv[4]);
        if(n>100000000||zLo<2||zLo>zHi||zHi>1000000000000ULL)return 2;
        const i128 A=zLo,N=24*static_cast<i128>(n);
        if(A*A*A<=1000000*N||6*(A-1)*(A-1)<=N){
            std::cerr<<"lower height is too small for the certified sign/height bounds\n";return 2;
        }
        const u64 q=floorCubic(N);
        if((q%2)&&oddCubic(q)==N){
            std::cerr<<"cancellation family exists at odd coordinate "<<q<<"; use raw ranges for nonzero j\n";return 2;
        }
        const u64 jCap=2063*zHi/20000;
        jLo=argc>=7?std::stoull(argv[5]):1;
        jHi=argc>=7?std::stoull(argv[6]):jCap;
        if(!jLo||jHi<jLo||jHi>jCap)return 2;
        if(argc==8)chunk=std::stoull(argv[7]);
    }else{
        n=std::stoull(argv[1]);jLo=std::stoull(argv[2]);jHi=std::stoull(argv[3]);
        zLo=std::stoull(argv[4]);zHi=std::stoull(argv[5]);if(argc==7)chunk=std::stoull(argv[6]);
    }
    if(n>100000000||!jLo||jHi<jLo||jHi>1000000000000ULL||zLo>zHi||zHi>1000000000000ULL||chunk<1||chunk>1000000)return 2;
    Search search(n,jHi,zLo,zHi,height,excluded);
    for(u64 lo=jLo;lo<=jHi;lo+=chunk)search.segment(lo,std::min(jHi,lo+chunk-1));
    const Counts c=search.counts;
    std::cout<<(total?"total ":height?"height ":"range ")<<n<<" "<<jLo<<" "<<jHi<<" "<<zLo<<" "<<zHi;
    if(total)std::cout<<" excludedHeight="<<excluded;
    std::cout<<" unsignedJ="<<c.j
      <<" withRoots="<<c.withRoots<<" oddZ="<<c.oddZ<<" exact="<<c.exact<<" squares="<<c.square
      <<" witnesses="<<c.witnesses<<"\n";
    return 0;
}
