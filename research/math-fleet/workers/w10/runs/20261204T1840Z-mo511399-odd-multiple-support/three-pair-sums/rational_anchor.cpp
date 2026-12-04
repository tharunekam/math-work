#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using i64=std::int64_t;
using wide=__int128_t;
using Triple=std::array<i64,3>;

i64 inverse(i64 a,i64 n) {
    i64 x=1,y=0,b=n;
    while(b) {
        const i64 q=a/b;
        const i64 t=a-q*b;a=b;b=t;
        const i64 z=x-q*y;x=y;y=z;
    }
    if(a!=1)std::abort();
    return (x%n+n)%n;
}

bool square(wide x) {
    if(x<=0)return false;
    constexpr std::uint64_t mask=0x0202021202030213ULL;
    if(!((mask>>static_cast<unsigned>(x%64))&1ULL))return false;
    i64 y=static_cast<i64>(std::sqrt(static_cast<long double>(x)));
    while(wide(y+1)*(y+1)<=x)++y;
    while(wide(y)*y>x)--y;
    return wide(y)*y==x;
}

std::vector<i64> roots(int X,const std::vector<int>& sieve) {
    std::vector<i64> R{0};
    i64 modulus=1;
    for(int q=X;q>1;) {
        const int p=sieve[q];
        int m=1;
        while(q%p==0){m*=p;q/=p;}
        std::vector<i64> local{1};
        if(m>2)local.push_back(m-1);
        if(p==2&&m>=8){local.push_back(m/2-1);local.push_back(m/2+1);}
        const i64 I=inverse(modulus,m);
        std::vector<i64> next;
        for(auto r:R)for(auto s:local)
            next.push_back(r+modulus*((((s-r)*I)%m+m)%m));
        R.swap(next);
        modulus*=m;
    }
    return R;
}

int main(int argc,char**argv) {
    if(argc!=3)return 1;
    const int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]);
    if(lo<1||hi<lo||hi>1000000)return 2;
    std::vector<int>sieve(hi+1);
    for(int p=2;p<=hi;p++)if(!sieve[p])
        for(int v=p;v<=hi;v+=p)if(!sieve[v])sieve[v]=p;
    i64 probed=0,edges=0,joins=0,triads=0,four=0;
    for(int X=lo;X<=hi;X++) {
        std::map<std::pair<i64,i64>,int>E;
        for(i64 r:roots(X,sieve)) {
            if(r<2||r>X-1)continue;
            i64 a=(r*r-1)/X;
            if(!a)continue;
            const i64 den=2*(r+1);
            const i64 maxmark=static_cast<i64>(std::sqrt(X))+1;
            for(i64 m=1;m<=maxmark;m++) {
                const i64 diff=m*den-X;
                if(!diff)continue;
                ++probed;
                const wide D=wide(diff)*diff*4;
                const wide N=wide(X)*den*den-4*wide(diff)*den;
                if(N<=0||N%D)continue;
                const wide bwide=N/D;
                if(bwide>INT64_MAX)std::abort();
                const i64 b=static_cast<i64>(bwide);
                if(a==b)continue;
                if(!square(1+wide(b)*X))std::abort();
                const auto key=std::minmax<i64>(a,b);
                const auto [it,ok]=E.emplace(key,static_cast<int>(m));
                if(!ok&&it->second!=m)std::abort();
            }
        }
        edges+=E.size();
        std::map<i64,std::vector<std::pair<i64,int>>>G;
        for(const auto& [p,m]:E){
            G[p.first].push_back({p.second,m});
            G[p.second].push_back({p.first,m});
        }
        std::set<Triple> models;
        for(const auto &[a,vs]:G)for(std::size_t i=0;i<vs.size();++i)
        for(std::size_t j=0;j<i;++j) {
            const auto [b,x]=vs[i];
            const auto [c,y]=vs[j];
            if(x==y||x==X||y==X)continue;
            ++joins;
            if(!square(1+wide(b)*y)||!square(1+wide(c)*x))continue;
            Triple abc{a,b,c};
            std::sort(abc.begin(),abc.end());
            if(!models.insert(abc).second)continue;
            std::set<int> marks{X,x,y};
            const auto it=E.find(std::minmax(b,c));
            if(it!=E.end()&&square(1+wide(a)*it->second))
                marks.insert(it->second);
            ++triads;
            if(marks.size()>=4)++four;
            std::cout<<X<<' '<<abc[0]<<' '<<abc[1]<<' '<<abc[2]<<' '<<marks.size();
            for(auto v:marks)std::cout<<' '<<v;
            std::cout<<'\n';
        }
    }
    std::cerr<<"X "<<lo<<' '<<hi<<" probed "<<probed<<" edges "<<edges
             <<" joins "<<joins<<" successful "<<triads<<" four "<<four<<'\n';
}
