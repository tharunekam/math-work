#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using U=std::uint32_t;
using W=std::uint64_t;
const std::vector<U> heights={1,3,2,8,4,7,5,24,15,6,120,13,11,10,9,21,20,17,35,41,29,14,73,39,48,33,34,12,161,40,168};
U inverse(U a,U p){
    long r=p,s=a,t=0,u=1;
    while(s){long q=r/s,n=r-q*s,v=t-q*u;r=s;s=n;t=u;u=v;}
    return U((t%p+p)%p);
}
std::vector<U> kernels(U x,U B,const std::vector<U>& primes){
    std::vector<U> res(B+1,1),left(B+1);
    for(U j=0;j<=B;++j)left[j]=1+x*j;
    for(U p:primes){
        if(W(p)*p>left.back()&&W(p)*p>1+W(x)*B)break;
        if(x%p==0)continue;
        for(U i=p-inverse(x%p,p);i<=B;i+=p){
            bool odd=false;
            do{left[i]/=p;odd=!odd;}while(left[i]%p==0);
            if(odd)res[i]*=p;
        }
    }
    for(U i=0;i<=B;++i)res[i]*=left[i];
    return res;
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    U low=std::stoul(argv[1]),high=std::stoul(argv[2]),B=std::stoul(argv[3]);
    if(low<1||low>high||high>B||B>10000000)return 2;
    U maxp=1;while(W(maxp)*maxp<1+168*W(B))++maxp;
    std::vector<bool> composite(maxp+1);std::vector<U> primes;
    for(U p=2;p<=maxp;++p)if(!composite[p]){
        primes.push_back(p);
        for(W v=W(p)*p;v<=maxp;v+=p)composite[v]=true;
    }
    std::vector<std::vector<U>> k;
    for(U x:heights)k.push_back(kernels(x,B,primes));
    std::vector<W> pairs(high+1),matches(high+1);
    for(U i=0;i+2<heights.size();++i){
        std::unordered_map<U,U> head;head.reserve(B*2);
        std::vector<U> next(B+1);
        for(U c=B;c>low;--c){auto [it,added]=head.try_emplace(k[i][c],0);next[c]=it->second;it->second=c;}
        for(U a=low;a<=high;++a){
            U ka=k[i][a];std::vector<U> gs(ka);
            for(U j=0;j<ka;++j)gs[j]=std::gcd(j,ka);
            for(U b=a+1;b<B;++b){
                U kb=k[i][b],g=gs[kb%ka];W want=W(ka/g)*(kb/g);
                if(want>1+W(heights[i])*B)continue;
                auto it=head.find(U(want));if(it==head.end())continue;
                for(U c=it->second;c;c=next[c]){
                    if(c<=b)continue;
                    ++pairs[a];
                    U mask=0;
                    for(U t=0;t<heights.size();++t){
                        U u=k[t][a],v=k[t][b],h=std::gcd(u,v);
                        if(W(u/h)*(v/h)==k[t][c])mask|=(1u<<t);
                    }
                    if((mask&((1u<<i)-1))||std::popcount(mask)<3)continue;
                    ++matches[a];
                    std::cout<<a<<" "<<b<<" "<<c<<" "<<mask<<"\n";
                }
            }
        }
    }
    for(U a=low;a<=high;++a)std::cerr<<a<<" "<<B<<" "<<pairs[a]<<" "<<matches[a]<<"\n";
}
