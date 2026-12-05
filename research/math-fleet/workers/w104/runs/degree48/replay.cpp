// Independent direct replay. Bytewise long-division tables reduce a polynomial
// product modulo x^24+x^4+x^3+x+1; all six field powers are evaluated explicitly.
#include <wmmintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint32_t;using V=uint64_t;
constexpr U q=1<<24,mask=q-1,h=q+1,eta=2097152;
constexpr V poly=q+0x1b;
void check(bool b,const char* message){if(!b)throw std::runtime_error(message);}
struct BinaryField{
    std::array<std::array<U,256>,3> high{};
    BinaryField(){
        for(unsigned part=0;part<3;++part)for(unsigned byte=1;byte<256;++byte){
            V n=V(byte)<<(24+8*part);
            for(int i=47;i>=24;--i)if((n>>i)&1)n^=poly<<(i-24);
            high[part][byte]=n;
        }
    }
    U mul(U a,U b)const{
        auto ab=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
        V p=_mm_cvtsi128_si64(ab);
        return (p&mask)^high[0][(p>>24)&255]^high[1][(p>>32)&255]^high[2][p>>40];
    }
    V product(V x,V y)const{
        U a=x&mask,b=x>>24,c=y&mask,d=y>>24, bd=mul(b,d);
        return (V(mul(a,d)^mul(b,c)^bd)<<24)|(mul(a,c)^mul(eta,bd));
    }
    V power(V a,V d)const{
        if(!a)return 0;
        V b=1;
        while(d){if(d&1)b=product(b,a);a=product(a,a);d>>=1;}
        return b;
    }
};
std::vector<std::string> columns(const std::string& s){
    std::vector<std::string> result;std::istringstream in(s);std::string t;
    while(std::getline(in,t,','))result.push_back(t);
    return result;
}
void check_row(const BinaryField& f,const std::vector<std::string>& row){
    check(row.size()==9,"malformed six-input entry");
    V d=std::stoull(row[2]),b=std::stoull(row[4]);
    std::array<V,3> x;
    for(U j=0;j<3;++j){
        x[j]=std::stoull(row[5+j]);check(x[j]<(V(q)*q)&&!(x[j]&1),"noncanonical input");
        check((f.power(x[j],d)^f.power(x[j]+1,d))==b,"six-input witness failed");
    }
    std::sort(x.begin(),x.end());check(x[0]<x[1]&&x[1]<x[2],"witness repeats an input pair");
}
int main(int argc,char**argv){
    check(argc==3,"usage: replay slice.csv final-both.csv");
    BinaryField f;
    V z=eta,tr=0;for(U j=0;j<24;++j){tr^=z;z=f.mul(z,z);}check(tr==1&&z==eta,"invalid nonsplit tower");
    std::ifstream slice(argv[1]),finish(argv[2]);std::string line;check(bool(std::getline(slice,line)),"missing slice");
    std::vector<U> residual;
    U tested=0,verified=0;
    for(U r=1;r<=q/2;++r){
        if(std::gcd(r,h)!=1)continue;
        // Reconstruct the complete degree-16 orbit directly, without testing mod 257.
        V d=mask-1+V(mask)*(V((r+h-(mask-1))%h)*(q/2)%h);
        U projected=d%65535;bool allowed=false;
        for(U shift=0;shift<16;++shift)if((projected+(1<<shift))%65535==0)allowed=true;
        if(!allowed)continue;
        check(bool(std::getline(slice,line)),"missing allowed slope");auto row=columns(line);
        check(row.size()==9&&std::stoul(row[0])==mask-1&&std::stoul(row[1])==r&&std::stoull(row[2])==d,"incomplete or inconsistent class list");
        ++tested;
        if(row[3]=="survives"){residual.push_back(r);check(std::stoull(row.back())==q/2,"incomplete slice");}
        else{check(row[3]=="6","unknown class");check_row(f,row);++verified;}
    }
    check(!std::getline(slice,line),"unexpected extra projected candidate");
    check(residual==std::vector<U>({1,256,65536}),"unrecognized residuals");
    check(bool(std::getline(finish,line)),"missing residual certificates");
    unsigned final_count=0;
    for(U expected:{256,65536}){
        check(bool(std::getline(finish,line)),"missing residual result");auto row=columns(line);
        V d=std::stoull(row[2]);check(d%mask==mask-1&&d%h==expected&&std::stoul(row[1])==expected,"wrong final class");
        check_row(f,row);++final_count;
    }
    check(!std::getline(finish,line),"unexpected extra final result");
    check(tested==64512&&verified==64509&&final_count==2,"final inventory mismatch");
    std::cout<<"normalized_candidates="<<tested<<" checked_slice_obstructions="<<verified<<" checked_full_field_rescues="<<final_count<<" surviving_inverse_orbits=1\n";
}
