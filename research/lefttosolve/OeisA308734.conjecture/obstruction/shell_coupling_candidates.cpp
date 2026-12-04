// Rank the exact joint multiplicity along one hostile progression, then hand
// the least-joint-count inputs to the separately implemented marginal evaluator.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using I=std::int64_t;
I powmod(I a,I n,I p){I r=1;for(;n;n/=2){if(n%2)r=r*a%p;a=a*a%p;}return r;}
int main(){
    constexpr I residue=2352055,step=2422728,lo=40000000001LL,hi=200000000000LL;
    I first=lo+((residue-lo)%step+step)%step,N=(hi-first)/step+1;
    int root=std::sqrt(double(hi));while(I(root+1)*(root+1)<=hi)++root;
    std::vector<bool>sieve(root+1,true);
    std::vector<I>ps,iv;
    for(int p=2;p<=root;++p)if(sieve[p]){
        ps.push_back(p);iv.push_back(step%p?powmod(step%p,p-2,p):0);
        if(I(p)*p<=root)for(int i=p*p;i<=root;i+=p)sieve[i]=false;
    }
    std::vector<I>J(N),remain(N);
    std::vector<int>weight(N);
    int offsets=0;
    for(auto ac:std::vector<std::pair<I,I>>{{1,1},{1,4},{4,1}}){
        for(I u=ac.first;u<hi;u*=9)for(I v=ac.second;u+v<=hi;v*=25){
            ++offsets;I s=u+v;
            for(I i=0;i<N;++i){remain[i]=first+i*step-s;weight[i]=remain[i]>0?4:0;}
            for(std::size_t t=0;t<ps.size();++t){
                I p=ps[t],delta=(s-first)%p;
                if(delta<0)delta+=p;
                I start=0,stride=p;
                if(iv[t])start=delta*iv[t]%p;
                else{if(delta)continue;stride=1;}
                for(I i=start;i<N;i+=stride)if(weight[i]){
                    int e=0;
                    while(remain[i]%p==0){remain[i]/=p;++e;}
                    if(p%4==3 && e%2)weight[i]=0;
                    if(p%4==1)weight[i]*=e+1;
                }
            }
            for(I i=0;i<N;++i){
                I r=remain[i];int w=weight[i];
                if(r==0)w=1;else if(r>1&&r%4==1)w*=2;else if(r%4==3)w=0;
                J[i]+=4*w;
            }
        }
    }
    std::vector<std::pair<I,I>>rank;
    for(I i=0;i<N;++i)rank.emplace_back(J[i],first+i*step);
    std::sort(rank.begin(),rank.end());
    std::cout<<"first="<<first<<" step="<<step<<" ceiling="<<hi<<" typed_offsets="<<offsets<<" screened="<<N<<"\n";
    for(int i=0;i<16;++i)std::cout<<rank[i].second<<" "<<rank[i].first<<"\n";
}
