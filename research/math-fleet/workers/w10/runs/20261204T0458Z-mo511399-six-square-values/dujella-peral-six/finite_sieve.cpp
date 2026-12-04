#include "polys.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>

using integer = __int128_t;
integer gcd128(integer a, integer b) {
    while (b != 0) {
        integer c = a % b;
        a = b;
        b = c;
    }
    return a;
}
int main() {
    int bound=0;
    for (auto const& row : bounds) for (int n : row) bound=std::max(bound,n);
    long parameters=0, nonsingular=0, considered=0, both_exterior=0, first=0, second=0;
    for (int p=0;p*p<bound;p++) {
        int P=p*p;
        for (int q=1;P+q*q<=bound;q++) {
            if (std::gcd(p,q)!=1) continue;
            parameters++;
            int Q=q*q;
            std::array<integer,5> v;
            integer factor=1;
            for(int i=0;i<=4;i++) {
                integer term=factor;
                for(int j=0;j<4-i;j++) term*=Q;
                v[i]=term; factor*=P;
            }
            auto poly=[&](int row) {
                integer val=0;
                for (int i=0;i<=4;i++) val+=polys[row][i]*v[i];
                return val;
            };
            std::array<integer,3> root={poly(0),poly(1),poly(2)};
            if(root[0]==root[1] || root[0]==root[2] || root[1]==root[2])continue;
            nonsingular++;
            std::array<int,3> ix={0,1,2};
            std::sort(ix.begin(),ix.end(),[&](int i,int j){return root[i]<root[j];});
            const auto low=root[ix[0]],mid=root[ix[1]],hi=root[ix[2]];
            for(int t=0;t<16;t++) {
                if(P+Q>bounds[t][ix[0]])continue;
                considered++;
                integer a=poly(3+2*(t/4)),b=poly(4+2*(t%4));
                if(a<=hi || b<=hi || a==b)continue;
                both_exterior++;
                if(gcd128(a-low,b-low)<=hi-low)continue;
                first++;
                if(gcd128(a-mid,b-mid)<=hi-mid)continue;
                second++;
                std::cout<<p<<' '<<q<<' '<<t<<'\n';
            }
        }
    }
    std::cerr<<parameters<<' '<<nonsingular<<' '<<considered<<' '<<both_exterior<<' '<<first<<' '<<second<<'\n';
}
