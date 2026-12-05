// Fix an imaginary derivative output, enumerate only selected trace values,
// and stream all potential norm ratios. Every reported triple is replayed
// at the original (un-normalized) power in the full quadratic field.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=std::uint32_t;
using V=std::uint64_t;
constexpr U m=23,q=1U<<m,mask=q-1,h=q+1;
constexpr V M=V(q)*q-1;
constexpr U low=33;
void ensure(bool b){if(!b)throw std::runtime_error("arithmetic invariant failed");}
U mul(U a,U b){
    V z=static_cast<V>(_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0)));
    V high=z>>m;z=(z&mask)^high^(high<<5);high=z>>m;
    return (z&mask)^high^(high<<5);
}
U halftrace(U a) {
    U x=a,r=x;
    for(U j=2;j<m;j+=2){x=mul(x,x);x=mul(x,x);r^=x;}
    return r;
}
V pack(U a,U b){return a|(V(b)<<m);}
V product(V x,V y){
    U a=x&mask,b=x>>m,c=y&mask,d=y>>m,ac=mul(a,c),bd=mul(b,d);
    return pack(ac^bd,mul(a^b,c^d)^ac);
}
V power(V x,V e){V y=1;while(e){if(e&1)y=product(y,x);x=product(x,x);e>>=1;}return y;}
V deriv(V x,V d){return power(x,d)^power(x^1,d);}
int main(int argc,char**argv){
    if(argc<2||argc>4)return 2;
    const U traces=argc>=3?std::stoul(argv[2]):400000;
    const U first_target=argc==4?std::stoul(argv[3]):1;
    ensure(traces>0 && traces<q-2 && first_target>0 && first_target<q-3);
    std::vector<U> log(q,q),exp(mask);
    U x=1;
    for(U j=0;j<mask;++j){ensure(x && log[x]==q);exp[j]=x;log[x]=j;x=mul(x,2);}
    ensure(x==1);
    auto pw=[&](U a,U i){return a?exp[V(log[a])*i%mask]:0U;};
    std::ifstream rows(argv[1]);
    U s,r,si,ri;V d;
    std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n"<<std::flush;
    while(rows>>s>>r>>d>>si>>ri){
        V e=d;
        for(U j=0;j<2*m && e%h!=1;++j)e=2*e%M;
        if(e%h!=1)continue;
        const U i=(e-1)/h;
        bool done=false;
        V examined=0;
        for(U target=first_target;target<first_target+3&&!done;++target){
            std::unordered_multimap<U,U> trace;
            trace.reserve(traces);
            for(U b=2;b<traces+2;++b){
                U denom=mul(b,pw(b^1,i));ensure(denom);
                trace.emplace(mul(target,exp[(mask-log[denom])%mask]),b);
            }
            std::unordered_map<U,std::array<V,2>> first;
            first.reserve(traces);
            for(U z=0;z<q&&!done;z+=2){
                U k=pw(z,i)^pw(z^1,i);
                auto hits=trace.equal_range(k);
                for(auto it=hits.first;it!=hits.second&&!done;++it){
                    U b=it->second,norm=mul(z,b^1),ib=exp[(mask-log[b])%mask];
                    U rhs=mul(norm,mul(ib,ib))^1,w=halftrace(rhs);
                    if((mul(w,w)^w)!=rhs)continue;
                    ++examined;
                    U A=mul(b,w),real=mul(A,mul(target,ib))^pw(norm^b^1,i);
                    if((real^target)<real){real^=target;A^=b;}
                    V raw=pack(A,b)&~V(1);
                    auto& prior=first[real];
                    if(!prior[0])prior[0]=raw;
                    else if(prior[0]!=raw&&!prior[1])prior[1]=raw;
                    else if(raw!=prior[0]&&raw!=prior[1]){
                        auto xs=std::array<V,3>{prior[0],prior[1],raw};
                        std::sort(xs.begin(),xs.end());
                        V out=deriv(raw,d);
                        for(V a:xs)ensure(deriv(a,d)==out&&deriv(a,e)==pack(real,target));
                        std::cout<<s<<','<<r<<','<<d<<",6,"<<out<<','<<xs[0]<<','<<xs[1]<<','<<xs[2]<<','<<examined<<std::endl;
                        done=true;
                    }
                }
            }
        }
        if(!done)std::cout<<s<<','<<r<<','<<d<<",unresolved,,,,,"<<examined<<std::endl;
    }
}
