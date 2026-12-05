#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=uint16_t;
struct Field {
    std::array<U,4096> log{};
    std::array<U,8190> exp{};
    Field() {
        bool ok=false;
        for(unsigned low=3;low<128 && !ok;low+=2) {
            std::fill(log.begin(),log.end(),4095);
            unsigned x=1,i=0;
            for(;i<4095 && log[x]==4095;++i) {
                log[x]=i;exp[i]=exp[i+4095]=x;
                x<<=1;if(x&4096)x^=4096|low;
            }
            ok=(i==4095 && x==1);
            if(ok)std::cerr<<"field polynomial="<<(4096|low)<<"\n";
        }
        if(!ok)throw std::runtime_error("primitive polynomial not found");
    }
    U mul(U a,U b) const{return a&&b?exp[log[a]+log[b]]:0;}
    U div(U a,U b) const{if(!b)throw std::runtime_error("pole");return a?exp[log[a]+4095-log[b]]:0;}
    U frob(U a,unsigned k) const{return a?exp[(unsigned(log[a])*(1u<<k))%4095]:0;}
};
struct Mobius {U a,b,c,d;};
using Fingerprint=std::array<U,17>;
int main(int argc,char**argv){
    if(argc!=2)return 1;
    unsigned s=std::stoul(argv[1]);if(s!=1&&s!=5)return 1;
    Field f;std::vector<U> constants,zs;
    for(U i=0;i<4096;++i) {
        if(f.frob(i,6)==i)constants.push_back(i);
        else if(zs.size()<17)zs.push_back(i);
    }
    std::map<Fingerprint,std::vector<Mobius>> outputs;
    size_t total=0;
    auto test=[&](U a,U b,U c,U d){
        if(f.mul(a,d)==f.mul(b,c))return;
        if(c ? (a>(a^1)) : (b>(b^1)))return;
        Fingerprint result;
        for(size_t k=0;k<zs.size();++k){
            U z=zs[k];
            auto x=[&](unsigned twist){
                return f.div(f.mul(f.frob(a,twist),z)^f.frob(b,twist),f.mul(f.frob(c,twist),z)^f.frob(d,twist));
            };
            U x0=x(0),xq=x(3),xs=x(s),xqs=x((3+s)%6);
            result[k]=f.div(xqs,f.mul(xs,f.mul(x0,xq)))^
                      f.div(xqs^1,f.mul(xs^1,f.mul(x0^1,xq^1)));
        }
        ++total;outputs[result].push_back({a,b,c,d});
    };
    for(U a:constants) for(U b:constants)test(a,b,0,1);
    for(U d:constants)for(U a:constants) for(U b:constants)test(a,b,1,d);
    std::map<size_t,size_t> counts;
    for(const auto& [fp,maps]:outputs){
        ++counts[maps.size()];
        if(maps.size()>=3){
            for(const auto& m:maps)std::cout<<m.a<<','<<m.b<<','<<m.c<<','<<m.d<<' ';
            std::cout<<'\n';
        }
    }
    std::cerr<<"sigma="<<s<<" normalized_maps="<<total<<" counts_by_multiplicity";
    for(const auto& [n,num]:counts)std::cerr<<' '<<n<<'='<<num;
    std::cerr<<'\n';
}
