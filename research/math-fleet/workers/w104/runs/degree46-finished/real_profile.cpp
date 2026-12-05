// Reconstruct all real derivative fibres for one unit power over GF(2^46).
// The trace-one representatives a+w have even a. A repeated trace determines
// both relative scalings and both conjugate pairs in each other real fibre.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint32_t;
using V=std::uint64_t;
constexpr U m=23,q=1U<<m,mask=q-1;
constexpr V order=V(q)*q-1;
void ensure(bool ok){if(!ok)throw std::runtime_error("degree-46 certificate invariant");}
U mul(U a,U b){
    auto t=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
    V z=static_cast<V>(_mm_cvtsi128_si64(t));
    V hi=z>>m;
    z=(z&mask)^hi^(hi<<5);
    hi=z>>m;
    return (z&mask)^hi^(hi<<5);
}
V pack(U a,U b){return a|(V(b)<<m);}
V tm(V a,V b){
    U A=a&mask,B=a>>m,C=b&mask,D=b>>m;
    U ac=mul(A,C),bd=mul(B,D);
    return pack(ac^bd,mul(A^B,C^D)^ac);
}
V power(V x,V e){
    V v=1;
    while(e){if(e&1)v=tm(v,x);x=tm(x,x);e>>=1;}
    return v;
}
V deriv(V x,V d){return power(x,d)^power(x^1,d);}
struct Fibre {
    V first=0,second=0;
    bool insert(V raw,std::array<V,3>& result){
        V code=(raw&~V(1))+1;
        if(code==first||code==second)return false;
        if(!first){first=code;return false;}
        if(!second){second=code;return false;}
        result={first-1,second-1,code-1};
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream source(argv[1]);
    ensure(bool(source));
    std::vector<U> log(q,q),ex(mask);
    U x=1;
    for(U j=0;j<mask;++j){
        ensure(x&&log[x]==q);log[x]=j;ex[j]=x;x=mul(x,2);
    }
    ensure(x==1);
    auto basePow=[&](U a,U d){return a?ex[V(log[a])*d%mask]:0U;};
    U s,r,si,ri;V d;
    std::cout<<"s,r,d,status,output,x0,x1,x2,trace_pairs_examined\n";
    while(source>>s>>r>>d>>si>>ri){
        ensure(d%mask==s);
        std::vector<Fibre> fibre(q);
        std::vector<U> firstTrace(q,q);
        std::array<V,3> points;
        bool found=false;U out=0,tested=0;
        auto add=[&](U y,V point){
            if(found)return;
            if(fibre[y].insert(point,points)){out=y;found=true;}
        };
        for(U a=0;a<q&&!found;a+=2) add(basePow(a,s)^basePow(a^1,s),a);
        for(U a=0;a<q&&!found;a+=2){
            ++tested;
            V u=pack(a,1),v=power(u,d);
            U g=v>>m;
            ensure(g);
            add(g,u);
            if(firstTrace[g]==q){firstTrace[g]=a;continue;}
            U c=firstTrace[g];
            for(U w:{U(a^c),U(a^c^1)}){
                ensure(w>1);
                U inv=ex[(mask-log[w])%mask];
                V z=pack(mul(a,inv),inv);
                V y=deriv(z,d);
                ensure((y>>m)==0);
                V conjugate=z^inv;
                ensure(deriv(conjugate,d)==y);
                add(U(y),z);add(U(y),conjugate);
            }
        }
        if(found){
            std::sort(points.begin(),points.end());
            ensure(points[0]<points[1]&&points[1]<points[2]);
            for(V z:points)ensure(deriv(z,d)==out&&deriv(z^1,d)==out);
            std::cout<<s<<','<<r<<','<<d<<",6,"<<out<<','<<points[0]<<','<<points[1]<<','<<points[2]<<','<<tested<<std::endl;
        }else{
            ensure(tested==q/2);
            std::cout<<s<<','<<r<<','<<d<<",real_at_most_four,,,,,"<<tested<<std::endl;
        }
    }
}
