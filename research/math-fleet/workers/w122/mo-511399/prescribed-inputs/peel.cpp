// Enumerate coefficient triples in [1,B] whose cubic is square at every listed input.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
using Ind=std::uint32_t;

U tag(U z) {
    z+=0x9e3779b97f4a7c15ULL;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}

int inverse(int x,int p) {
    int a=x,b=p;
    std::int64_t m=1,n=0;
    while(b){ int q=a/b; int r=a-q*b; a=b;b=r;auto h=m-q*n;m=n;n=h; }
    return (m%p+p)%p;
}

std::vector<unsigned> primes_to(unsigned n) {
    std::vector<bool> composite(n+1);
    std::vector<unsigned> ps;
    for(unsigned i=2;i<=n;++i) if(!composite[i]){
        ps.push_back(i);
        for(U j=U(i)*i;j<=n;j+=i) composite[j]=true;
    }
    return ps;
}

int main(int argc,char**argv) {
    if(argc<4) return 2;
    unsigned B=std::stoul(argv[1]),n=argc-2;
    std::vector<unsigned> xs;
    for(int i=2;i<argc;++i) xs.push_back(std::stoul(argv[i]));
    if(B<3 || B>5000000 || U(B+1)*n>=UINT32_MAX || *std::min_element(xs.begin(),xs.end())==0) return 2;
    std::set<unsigned> unique(xs.begin(),xs.end());
    if(unique.size()!=n) return 2;
    using Vec=std::vector<Ind>;
    std::vector<Vec> features(B+1);
    std::vector<unsigned char> live(B+1,1);
    live[0]=0;
    std::vector<U> sig(B+1),rem(B+1);
    std::vector<Ind> count(U(B+1)*n);
    auto feature=[&](unsigned a,unsigned i,U prime){
        if(prime>=B){live[a]=0;return;}
        auto id=Ind(U(i)*(B+1)+prime);
        features[a].push_back(id);
        sig[a]^=tag(id);
    };
    for(unsigned i=0;i<n;++i){
        unsigned x=xs[i];
        U max=U(B)*x+1;
        unsigned lim=unsigned(std::sqrt(static_cast<long double>(max)));
        while(U(lim+1)*(lim+1)<=max)++lim;
        while(U(lim)*lim>max)--lim;
        if(lim>20000000) return 2;
        for(unsigned a=1;a<=B;++a) rem[a]=U(a)*x+1;
        for(auto p:primes_to(lim)){
            if(x%p==0)continue;
            unsigned a0=p-inverse(x%p,p);
            for(U a=a0;a<=B;a+=p){
                if(!live[a])continue;
                bool odd=false;
                do{rem[a]/=p;odd=!odd;}while(rem[a]%p==0);
                if(odd)feature(a,i,p);
            }
        }
        for(unsigned a=1;a<=B;++a) if(live[a] && rem[a]>1) feature(a,i,rem[a]);
    }
    for(unsigned a=1;a<=B;++a) if(live[a])
        for(auto f:features[a])++count[f];
    unsigned rounds=0;
    for(;;){
        bool changed=false;
        for(unsigned a=1;a<=B;++a) if(live[a]){
            bool remove=false;
            for(auto f:features[a]) if(count[f]<2){remove=true;break;}
            if(remove){
                changed=true;live[a]=0;
                for(auto f:features[a])--count[f];
            }
        }
        if(!changed)break;
        ++rounds;
    }
    Vec candidates;
    std::unordered_map<Ind,Vec> by_feature;
    std::unordered_map<U,Vec> by_sig;
    for(unsigned a=1;a<=B;++a) if(live[a]){
        candidates.push_back(a);
        by_sig[sig[a]].push_back(a);
        for(auto f:features[a])by_feature[f].push_back(a);
    }
    U trials=0,found=0;
    for(auto a:candidates){
        auto &ff=features[a];
        auto pivot=std::min_element(ff.begin(),ff.end(),[&](Ind f,Ind g){return count[f]<count[g];});
        const auto &partners=pivot==ff.end()?candidates:by_feature[*pivot];
        for(auto b:partners)if(a<b){
            ++trials;
            auto it=by_sig.find(sig[a]^sig[b]);
            if(it==by_sig.end())continue;
            for(auto c:it->second){
                if(c<=a || c==b || (ff.empty() && c<b))continue;
                Vec xx;
                std::set_symmetric_difference(ff.begin(),ff.end(),features[b].begin(),features[b].end(),std::back_inserter(xx));
                if(xx!=features[c])continue;
                ++found;
                std::cout<<a<<' '<<std::min(b,c)<<' '<<std::max(b,c)<<'\n';
            }
        }
    }
    std::cerr<<"bound "<<B<<" survivors "<<candidates.size()<<" rounds "<<rounds<<" pairs "<<trials<<" triples "<<found<<"\n";
}
