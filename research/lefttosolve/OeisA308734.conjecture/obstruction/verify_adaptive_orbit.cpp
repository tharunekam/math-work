// Independent enumeration. No matrix canonicalization before applying a move.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using I = std::int64_t;
using Q = std::array<I,4>;
Q multiply(Q x,Q y) {
    auto [a,b,c,d]=x; auto [e,f,g,h]=y;
    return {a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e};
}
std::vector<Q> doubled_divisors(I p) {
    std::vector<Q> result;
    for(I a=-8;a<=8;++a) for(I b=-8;b<=8;++b)
    for(I c=-8;c<=8;++c) for(I d=-8;d<=8;++d) {
        if(a*a+b*b+c*c+d*d!=4*p) continue;
        if((a-b)%2 || (a-c)%2 || (a-d)%2) continue;
        result.push_back({a,b,c,d});
    }
    return result;
}
int rough(I x,I allowed) {
    assert(x>=0);
    if(x==0)return 100;
    for(I p:{I(2),allowed})while(x%p==0)x/=p;
    int count=0;
    for(I t=2;t*t<=x;++t)while(x%t==0){x/=t;++count;}
    return count+(x>1);
}
int score(Q z) {
    int best=200;
    for(int i=0;i<4;++i)for(int j=0;j<4;++j)
        if(i!=j)best=std::min(best,rough(z[i],3)+rough(z[j],5));
    return best;
}
__int128_t norm(Q z) {
    __int128_t out=0;
    for(I x:z)out+=static_cast<__int128_t>(x)*x;
    return out;
}
int main() {
    const Q source={14641,531441,2734375,21208998746};
    const Q target={1,1,11335659945,17925525074};
    assert(norm(source)==norm(target) && score(source)==1 && score(target)==0);
    std::set<Q> combined;
    for(I p:{2,3,5,7,11,13}) {
        auto h=doubled_divisors(p);
        std::set<Q> orbit;
        auto perm=source;
        do {
            for(int mask=0;mask<16;++mask) {
                Q input=perm;
                for(int i=0;i<4;++i)if(mask>>i&1)input[i]=-input[i];
                for(Q left:h) {
                    Q l=multiply(left,input);
                    for(Q right:h) {
                        Q z=multiply(l,right);
                        if(z[0]%(4*p)||z[1]%(4*p)||z[2]%(4*p)||z[3]%(4*p))continue;
                        for(I& x:z)x=std::abs(x)/(4*p);
                        std::sort(z.begin(),z.end());
                        orbit.insert(z);
                    }
                }
            }
        }while(std::next_permutation(perm.begin(),perm.end()));
        std::cout<<"p="<<p<<" quaternion_factors="<<h.size()
                 <<" canonical_integer_images="<<orbit.size()<<"\n";
        combined.insert(orbit.begin(),orbit.end());
    }
    std::map<int,int> histogram;
    for(Q x:combined) {
        assert(norm(x)==norm(source));
        auto s=score(x);
        if(s<=1)assert(x==source);
        ++histogram[s];
    }
    assert(combined.count(source) && combined.size()==55);
    std::cout<<"distinct_images="<<combined.size()<<"\n";
    for(auto [s,count]:histogram)std::cout<<"rough_score="<<s<<" images="<<count<<"\n";
    std::cout<<"original is the sole image with score at most 1; independent target witness verified\n";
}
