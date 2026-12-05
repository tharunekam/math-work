// Independently enumerate each residue class by j, then k, in the full positive index box.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
constexpr int K=2520;

struct Orbit {
    std::vector<std::array<int,5>> marks;
    std::vector<std::array<int,2>> slopes;
};
struct Prime {
    int p;
    std::vector<char> qr;
    std::array<Orbit,2> orbit;
};

int reduce(I n,int p) { const I r=n%p; return static_cast<int>(r<0?r+p:r); }

Prime prepare(int p) {
    assert(p%2==1);
    for(int z=2;z*z<=p;++z)assert(p%z);
    Prime out{p,std::vector<char>(p),{}};
    for(int z=0;z<p;++z)out.qr[reduce(I(z)*z,p)]=1;
    for(int seed=0;seed<=1;++seed) {
        int t=(seed?47:4)%p,s=(seed?274:27)%p;
        const int start_t=t,start_s=s;
        int tn=reduce(1057LL*t+184LL*s+736,p),sn=reduce(6072LL*t+1057LL*s+4232,p);
        const int t_first=tn,s_first=sn;
        auto& curve=out.orbit[seed];
        do {
            const int upper=reduce((21LL*t+13+3LL*s)*((p+1)/2),p);
            const int lower=reduce((21LL*t+13-3LL*s)*((p+1)/2),p);
            const int h1=reduce((16LL*t+20)*t+5,p);
            const int h2=reduce(((144LL*t+276)*t+157)*t+24,p);
            curve.marks.push_back({t,reduce(4LL*t+1,p),lower,upper,reduce(I(h1)*h2,p)});
            curve.slopes.push_back({reduce(12LL*t+7,p),reduce((12LL*t+19)*t+8,p)});
            const int tnew=reduce(2114LL*tn-t+1472,p),snew=reduce(2114LL*sn-s,p);
            t=tn;s=sn;tn=tnew;sn=snew;
            assert(curve.marks.size()<=static_cast<unsigned>(2*p+3));
        } while(t!=start_t || s!=start_s || tn!=t_first || sn!=s_first);
    }
    return out;
}

int main() {
    int limit,prime_count;
    if(!(std::cin>>limit>>prime_count))return 2;
    std::vector<Prime> aux;
    for(int i=0;i<prime_count;++i){int p;std::cin>>p;aux.push_back(prepare(p));}
    I after=0,retained=0;
    for(int row=0;row<20;++row) {
        int recipient,donor,section,diagonal,last,exceptions;
        std::cin>>recipient>>donor>>section>>diagonal>>last>>exceptions;
        std::vector<std::vector<int>> by_j(K);
        for(int i=0;i<K;++i) {
            if(diagonal)by_j[i].push_back(i);
            if(last && (!diagonal || i!=K-1))by_j[i].push_back(K-1);
        }
        for(int i=0;i<exceptions;++i){int j,k;std::cin>>j>>k;by_j[j].push_back(k);}
        for(int j=0;j<=limit;++j)for(int k0:by_j[j%K])for(int k=k0;k<=limit;k+=K) {
            if(j==k && (recipient==donor || (recipient==0 && donor==1 && section==2)
                                         || (recipient==1 && donor==0 && section==3))) continue;
            ++after;
            bool ok=true;
            for(const auto& pr:aux) {
                const auto& a=pr.orbit[recipient].slopes;
                const auto& b=pr.orbit[donor].marks;
                const auto slopes=a[static_cast<unsigned>(j)%a.size()];
                const I x=b[static_cast<unsigned>(k)%b.size()][section];
                const int val=reduce(((x+1)*(slopes[0]*x+1)%pr.p)*(slopes[1]*x+1),pr.p);
                if(!pr.qr[val]) {ok=false;break;}
            }
            if(ok) {++retained;std::cout<<"retained "<<recipient<<' '<<donor<<' '<<section<<' '<<j<<' '<<k<<'\n';}
        }
    }
    assert(std::cin);
    std::cout<<after<<' '<<retained<<'\n';
}
