#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <wmmintrin.h>
using Word=std::uint64_t;
struct Elem{
    std::array<Word,4> w{};
    Elem(Word low=0){w[0]=low;}
    Elem& operator^=(const Elem& e){for(unsigned i=0;i<4;i++)w[i]^=e.w[i];return *this;}
    friend Elem operator^(Elem a,const Elem& b){return a^=b;}
    bool operator==(const Elem& e) const{return w==e.w;}
    bool operator!=(const Elem& e) const{return w!=e.w;}
    explicit operator bool() const{return *this!=Elem(0);}
};
using Poly=std::vector<Elem>;
static std::string hex(Elem a){
    std::ostringstream o;o<<std::hex;
    int i=3;while(i>0&&!a.w[i])--i;
    o<<a.w[i];while(i--){o<<std::setw(16)<<std::setfill('0')<<a.w[i];}
    return o.str();
}
struct Field{
    int n,limbs,tail;
    Word low,mask;
    Field(int m,Word p):n(m),limbs((m+63)/64),tail(m%64),low(p),mask((Word(1)<<tail)-1){
        if(!tail||limbs>4||tail==0||p>=(1u<<25))throw std::runtime_error("invalid modulus");
    }
    static void xor_product(Word* a,Word x,Word y){
        auto t=_mm_clmulepi64_si128(_mm_set_epi64x(0,x),_mm_set_epi64x(0,y),0);
        Word tmp[2];std::memcpy(tmp,&t,sizeof(t));a[0]^=tmp[0];a[1]^=tmp[1];
    }
    Elem fold(Word* a)const{
        // Fold all bits from degree n upwards. The small modulus tail gives a
        // strict degree decrease with each pass, including the top partial limb.
        Word top[4]={};
        for(int j=0;j<limbs;++j)top[j]=(a[limbs-1+j]>>tail)|(a[limbs+j]<<(64-tail));
        a[limbs-1]&=mask;
        std::fill(a+limbs,a+2*limbs+1,0);
        for(int j=0;j<limbs;++j)xor_product(a+j,top[j],low);
        Word extra=(a[limbs-1]>>tail)|(a[limbs]<<(64-tail));
        a[limbs-1]&=mask;
        xor_product(a,extra,low);
        Elem v;std::copy(a,a+limbs,v.w.begin());return v;
    }
    Elem mul(const Elem& a,const Elem& b) const{
        Word tmp[9]={};
        for(int i=0;i<limbs;i++)for(int j=0;j<limbs;j++)
            xor_product(tmp+i+j,a.w[i],b.w[j]);
        return fold(tmp);
    }
    Elem sq(const Elem& a)const{
        Word tmp[9]={};
        for(int i=0;i<limbs;i++)xor_product(tmp+2*i,a.w[i],a.w[i]);
        return fold(tmp);
    }
    Elem inv(const Elem& a)const{
        if(!a)throw std::runtime_error("inverse of zero");
        // a^(2^n−2) using an addition chain for the exponent n−1.
        unsigned length=1;
        Elem u=a;
        unsigned bit=1;while((bit<<1)<=unsigned(n-1))bit<<=1;
        for(bit>>=1;bit;bit>>=1){
            Elem v=u;
            for(unsigned j=0;j<length;j++)v=sq(v);
            u=mul(u,v);length*=2;
            if((n-1)&bit){u=mul(sq(u),a);++length;}
        }
        return sq(u);
    }
};
