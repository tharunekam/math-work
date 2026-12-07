#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <utility>

using N = std::uint64_t;

N ds(N x) {
    N t=10;
    while (x>=t) t*=10;
    return t;
}
N floor_sqrt(N n) {
    N a=0,b=1;
    while (b<=n/b) b*=2;
    while (b-a>1) {
        N m=(a+b)/2;
        if (m<=n/m) a=m; else b=m;
    }
    return a;
}
int main() {
    const N high=999999999999999ULL, bound=floor_sqrt(high);
    std::vector<unsigned> least(bound+1);
    for(N p=2;p<=bound;++p) {
        if(least[p]) continue;
        least[p]=p;
        if(p<=bound/p)for(N v=p*p;v<=bound;v+=p)if(!least[v])least[v]=p;
    }
    using Factor=std::pair<unsigned,unsigned>;
    auto factors=[&](N a) {
        std::vector<Factor> f;
        while(a>1) {
            unsigned p=least[a],e=0;
            do{a/=p;++e;}while(a%p==0);
            f.push_back({p,e});
        }
        return f;
    };
    N count=0,fs=0;
    for(N b=1;b<=high/b/b;b+=2) {
        auto fb=factors(b);
        if(std::any_of(fb.begin(),fb.end(),[](Factor v){return v.second!=1;}))continue;
        N b3=b*b*b,top=floor_sqrt(high/b3),amin=(b%5==0)?1:5,inc=2*amin;
        for(N a=amin;a<=top;a+=inc) {
            N n=a*a*b3;auto fa=factors(a);std::size_t i=0,j=0;++count;
            unsigned __int128 c=0;N certified=1;
            while(i<fa.size()||j<fb.size()) {
                unsigned pa=i<fa.size()?fa[i].first:UINT32_MAX;
                unsigned pb=j<fb.size()?fb[j].first:UINT32_MAX;
                unsigned p=std::min(pa,pb),e=0;
                if(pa==p){e+=2*fa[i].second;++i;}
                if(pb==p){e+=3*fb[j].second;++j;}
                if(c<=n)c=(c*ds(p)+p)*ds(e)+e;
                for(unsigned k=0;k<e;++k)certified*=p;
            }
            if(certified!=n||n%2==0||n%5!=0)std::abort();
            if(c==n){++fs;std::cout<<"FIXED "<<n<<"\n";}
        }
    }
    std::cout<<"height="<<high<<" candidates="<<count<<" fixed="<<fs<<"\n";
}
