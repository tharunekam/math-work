#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>

using U=std::uint32_t;
using W=std::uint64_t;
using Fingerprints=std::array<std::uint16_t,32>;
const std::vector<U> heights={1,3,2,8,4,7,5,24,15,6,120,13,11,10,9,21,20,17,35,41,29,14,73,39,48,33,34,12,161,40,168};

U inverse(U a,U p){
    long r=p,s=a,t=0,u=1;
    while(s){long q=r/s,n=r-q*s,v=t-q*u;r=s;s=n;t=u;u=v;}
    return U((t%p+p)%p);
}

std::uint16_t prime_tag(W p){
    p+=0x9e3779b97f4a7c15ULL;
    p=(p^(p>>30))*0xbf58476d1ce4e5b9ULL;
    p=(p^(p>>27))*0x94d049bb133111ebULL;
    return std::uint16_t(p^(p>>31));
}

std::vector<U> kernels(U t,U B,const std::vector<U>& primes,std::vector<Fingerprints>& tag){
    U x=heights[t];
    std::vector<U> res(B+1,1),left(B+1);
    for(U j=0;j<=B;++j)left[j]=1+x*j;
    for(U p:primes){
        if(W(p)*p>1+W(x)*B)break;
        if(x%p==0)continue;
        auto h=prime_tag(p);
        for(U i=p-inverse(x%p,p);i<=B;i+=p){
            bool odd=false;
            do{left[i]/=p;odd=!odd;}while(left[i]%p==0);
            if(odd){res[i]*=p;tag[i][t]^=h;}
        }
    }
    for(U i=0;i<=B;++i)if(left[i]>1){res[i]*=left[i];tag[i][t]^=prime_tag(left[i]);}
    return res;
}

std::vector<U> divisors(U n){
    std::vector<U> out;
    for(U i=1;W(i)*i<=n;++i)if(n%i==0){
        out.push_back(i);if(i!=n/i)out.push_back(n/i);
    }
    return out;
}

int main(int argc,char** argv){
    if(argc!=4)return 2;
    U low=std::stoul(argv[1]),high=std::stoul(argv[2]),B=std::stoul(argv[3]);
    if(low<1||low>high||high>B||B>10000000)return 2;
    U maxp=1;while(W(maxp)*maxp<1+168*W(B))++maxp;
    std::vector<bool> composite(maxp+1);std::vector<U> primes;
    for(U p=2;p<=maxp;++p)if(!composite[p]){
        primes.push_back(p);for(W v=W(p)*p;v<=maxp;v+=p)composite[v]=true;
    }
    std::vector<Fingerprints> tag(B+1);
    std::vector<std::vector<U>> k;
    for(U i=0;i<heights.size();++i)k.push_back(kernels(i,B,primes,tag));
    std::vector<W> pairs(high+1),matches(high+1);
    for(U i=0;i+2<heights.size();++i){
        std::unordered_map<U,U> head;head.reserve(B*2);
        std::vector<U> next(B+1);
        for(U c=B;c>low;--c){auto [it,added]=head.try_emplace(k[i][c],0);next[c]=it->second;it->second=c;}
        U M=1+heights[i]*B;
        for(U a=low;a<=high;++a){
            U ka=k[i][a];
            auto exact=[&](U b,U c){
                ++pairs[a];
                unsigned sum=0;
                for(unsigned t=0;t<31;++t)sum+=(tag[a][t]^tag[b][t]^tag[c][t])==0;
                if(sum<3)return;
                U mask=0;
                for(unsigned t=0;t<31;++t){
                    U u=k[t][a],v=k[t][b],g=std::gcd(u,v);
                    if(W(u/g)*(v/g)==k[t][c])mask|=1u<<t;
                }
                if((mask&((1u<<i)-1))||std::popcount(mask)<3)return;
                ++matches[a];
                std::cout<<a<<" "<<b<<" "<<c<<" "<<mask<<"\n";
            };
            auto ds=divisors(ka);
            W cost=0;for(U g:ds)cost+=M/std::max(g,ka/g);
            if(cost<B/2){
                for(U g:ds){
                    U other=ka/g;
                    if(g>other)continue;
                    for(U u=1;u<=M/std::max(g,other);++u){
                        auto h=head.find(g*u);
                        if(h==head.end())continue;
                        if(std::gcd(u,ka)!=1)continue;
                        auto j=head.find(other*u);if(j==head.end())continue;
                        for(U b=h->second;b;b=next[b])if(b>a){
                            for(U c=j->second;c;c=next[c])if(c>a&&b!=c&&(g!=other||b<c))
                                exact(std::min(b,c),std::max(b,c));
                        }
                    }
                }
            }else{
                std::vector<U> gcd_table;
                if(ka<B/4){
                    gcd_table.resize(ka);
                    for(U j=0;j<ka;++j)gcd_table[j]=std::gcd(j,ka);
                }
                for(U b=a+1;b<B;++b){
                    U kb=k[i][b],g=gcd_table.empty()?std::gcd(kb,ka):gcd_table[kb%ka];
                    W want=W(ka/g)*(kb/g);
                    if(want>M)continue;
                    auto it=head.find(U(want));if(it==head.end())continue;
                    for(U c=it->second;c;c=next[c])if(c>b)exact(b,c);
                }
            }
        }
    }
    for(U a=low;a<=high;++a)std::cerr<<a<<" "<<B<<" "<<pairs[a]<<" "<<matches[a]<<"\n";
}
