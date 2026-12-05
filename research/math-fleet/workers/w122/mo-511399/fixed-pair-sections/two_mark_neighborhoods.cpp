#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U=std::uint32_t;
using W=std::uint64_t;
using Pair=std::pair<U,U>;

long inverse(long a,long m){
    long r=a,s=m,x=1,y=0;
    while(s){long q=r/s;long t=r-q*s;r=s;s=t;t=x-q*y;x=y;y=t;}
    return (x%m+m)%m;
}
U sf(U n){
    for(U p=2;W(p)*p<=n;++p)while(n%(p*p)==0)n/=p*p;
    return n;
}

int main(int argc,char**argv){
    if(argc!=4)return 2;
    U B=std::stoul(argv[1]),H=std::stoul(argv[2]);if(B<2||B>4000||W(B)*H>110000000)return 2;
    bool only=std::string(argv[3])=="matched";
    U block=256,root=std::sqrt(1+W(B)*H);
    std::vector<bool> composite(root+1);
    std::vector<std::vector<Pair>> progressions(B+1);
    for(U p=2;p<=root;++p)if(!composite[p]){
        for(U n=p*p;n<=root;n+=p)composite[n]=true;
        U pp=p*p;
        for(U a=1;a<=B;++a)if(a%p)progressions[a].push_back({pp,U(pp-inverse(a,pp))});
    }
    std::vector<std::vector<U>> fibers((B+1)*(B+1));
    std::vector<U> k((B+1)*block);
    std::vector<Pair> v(B);
    W incidences=0,pairs=0,printed=0;
    for(U lo=1;lo<=H;lo+=block){
        U stop=std::min(H+1,lo+block);
        for(U a=1;a<=B;++a){
            U* row=&k[a*block];
            for(U x=lo;x<stop;++x)row[x-lo]=1+a*x;
            for(auto [pp,r]:progressions[a]){
                U j=(r+pp-lo%pp)%pp;
                for(;j<stop-lo;j+=pp)while(row[j]%pp==0)row[j]/=pp;
            }
        }
        for(U x=lo;x<stop;++x){
            for(U a=1;a<=B;++a)v[a-1]={k[a*block+x-lo],a};
            std::sort(v.begin(),v.end());
            for(U i=0;i<B;){U j=i+1;while(j<B&&v[j].first==v[i].first)++j;
                for(U f=i;f<j;++f)for(U h=f+1;h<j;++h){
                    fibers[v[f].second*(B+1)+v[h].second].push_back(x);++incidences;
                }
                i=j;
            }
        }
    }
    for(U a=1;a<=B;++a)for(U b=a+1;b<=B;++b){
        U field=sf(a*b);
        const auto& xs=fibers[a*(B+1)+b];
        for(U i=0;i<xs.size();++i)for(U j=i+1;j<xs.size();++j){
            ++pairs;U u=sf(xs[i]),v=sf(xs[j]),d=std::gcd(u,v);
            if(u!=v && (!only || W(u/d)*(v/d)==field)){
                std::cout<<a<<" "<<b<<" "<<xs[i]<<" "<<xs[j]<<"\n";++printed;
            }
        }
    }
    std::cerr<<"marked-pair incidences "<<incidences<<" height pairs "<<pairs<<" emitted "<<printed<<"\n";
}
