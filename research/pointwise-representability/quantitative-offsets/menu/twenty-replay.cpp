// Independently test the complete CRT cover at the published upper cutoffs.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Wide = unsigned __int128;
constexpr std::array<unsigned,10> shifts{0,3,4,5,6,7,9,10,12,13};
constexpr std::array<unsigned,5> mods{27,7,11,19,547};
using Mask = std::bitset<547>;

struct Row {
    Wide cost;
    std::array<Mask,5> possible;
};

Wide read_wide(const std::string& s) {
    Wide n=0;
    for (char c:s) {
        assert(c>='0' && c<='9');
        n=10*n+(c-'0');
    }
    return n;
}

std::string decimal(Wide x) {
    std::string s;
    do { s.push_back('0'+static_cast<int>(x%10)); x/=10; } while(x);
    std::reverse(s.begin(),s.end());
    return s;
}

std::vector<Row> rows(int r, unsigned denom, Wide cap) {
    std::vector<Row> out;
    for (int a:{1,4,16,64}) for (int c:{1,4,16,64}) {
        if (denom==4 && (a>4 || c>4)) continue;
        int rem=(r+136-a-c)%denom;
        if (rem!=1 && !(denom==8 && (rem==2 || rem==5))) continue;
        for (Wide A=81*a; ; A*=9) {
            std::array<Wide,14> u{};
            u[0]=A;
            for(size_t i=1;i<u.size();++i) u[i]=9*u[i-1];
            if(u.back()>cap) break;
            for(Wide C=c;u.back()+C<=cap;C*=25) {
                Row row{};
                row.cost=u.back()+C;
                for(size_t k=0;k<mods.size();++k) {
                    unsigned p=mods[k];
                    for(unsigned t=0;t<p;++t) {
                        unsigned divisible=0;
                        bool ok=true;
                        for(unsigned j:shifts) {
                            unsigned residual=(t+p-static_cast<unsigned>((u[j]+C)%p))%p;
                            if(p==27) {
                                if (residual%3==0 && (residual%9!=0 || residual==0)) {
                                    ok=false;
                                    break;
                                }
                            } else if(residual==0 && ++divisible>1) {
                                ok=false;
                                break;
                            }
                        }
                        row.possible[k].set(t,ok);
                    }
                }
                out.push_back(row);
            }
        }
    }
    std::sort(out.begin(),out.end(),[](const Row& x,const Row& y){return x.cost<y.cost;});
    return out;
}

int main() {
    unsigned r,denom;
    std::string bound;
    while (std::cin>>denom>>r>>bound) {
        auto candidates=rows(r,denom,read_wide(bound));
        Wide worst=0;
        unsigned long covered=0;
        for(unsigned m=0;m<27*7*11*19;++m) {
            Mask seen;
            for(const auto& row:candidates) {
                bool eligible=true;
                for(unsigned i=0;i<4;++i)
                    if(!row.possible[i][m%mods[i]]) {eligible=false;break;}
                if(!eligible) continue;
                seen|=row.possible.back();
                if(seen.all()) {worst=std::max(worst,row.cost);break;}
            }
            assert(seen.all());
            covered+=seen.count();
        }
        assert(worst==read_wide(bound) && covered==21607047);
        std::cout<<"mod "<<denom<<" class "<<r<<", "<<covered<<" CRT vectors, maximum "<<decimal(worst)<<'\n';
    }
}
