// Independent direct replay. Bytewise long-division tables reduce a polynomial
// product modulo x^30+x+1; all six field powers are evaluated explicitly.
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
constexpr U q=1u<<30,mask=q-1,h=q+1,eta=1u<<29;
constexpr V poly=q+3;
void check(bool b,const char* message){if(!b)throw std::runtime_error(message);}
struct BinaryField{
    std::array<std::array<U,256>,4> high{};
    BinaryField(){
        for(unsigned part=0;part<4;++part)for(unsigned byte=1;byte<256;++byte){
            V n=V(byte)<<(30+8*part);
            for(int i=61;i>=30;--i)if((n>>i)&1)n^=poly<<(i-30);
            high[part][byte]=n;
        }
    }
    U mul(U a,U b)const{
        auto ab=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
        V p=_mm_cvtsi128_si64(ab);
        return (p&mask)^high[0][(p>>30)&255]^high[1][(p>>38)&255]^high[2][(p>>46)&255]^high[3][p>>54];
    }
    V product(V x,V y)const{
        U a=x&mask,b=x>>30,c=y&mask,d=y>>30, bd=mul(b,d);
        return (V(mul(a,d)^mul(b,c)^bd)<<30)|(mul(a,c)^mul(eta,bd));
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
int main(int argc, char** argv) {
    check(argc >= 2, "usage: replay60 one-or-more-CSV-files");
    BinaryField field;
    V z = eta, tr = 0;
    for (U i = 0; i < 30; ++i) { tr ^= z; z = field.mul(z, z); }
    check(tr == 1 && z == eta, "invalid quadratic tower");
    for (int file = 1; file < argc; ++file) {
        std::ifstream in(argv[file]); std::string line;
        check(bool(std::getline(in, line)), "missing certificate file");
        size_t checked = 0, open = 0;
        while (std::getline(in, line)) {
            auto row = columns(line);
            check(row.size() == 9, "bad row width");
            if (row[3] == "open") { ++open; continue; }
            check(row[3] == "6", "bad row outcome");
            V d = std::stoull(row[2]);
            check(d % mask == std::stoul(row[0]) && d % h == std::stoul(row[1]), "wrong exponent");
            check_row(field, row); ++checked;
        }
        std::cout << argv[file] << " verified_six_input_rows=" << checked << " open=" << open << '\n';
    }
}
