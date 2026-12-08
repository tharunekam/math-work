// Independent C++17 capacity replay. The p-adic maximization below enumerates
// anchor paths and their first unoccupied next digit instead of recursing.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <utility>
#include <vector>

using Num=std::uint64_t;

std::vector<Num> terms(Num base,Num limit) {
    std::set<Num> values;
    for(Num a=1;a<=64;a*=4)
        for(Num v=a;v<=limit;v*=base)
            values.insert(v);
    return {values.begin(),values.end()};
}

std::vector<Num> offsets(int r,Num bound) {
    std::set<Num> all;
    auto xs=terms(9,bound), ys=terms(25,bound);
    for(Num x:xs) for(Num y:ys) {
        if(x+y>bound)break;
        Num free=(r+8-((x+y)%8))%8;
        if(free==1 || free==2 || free==5) all.insert(x+y);
    }
    return {all.begin(),all.end()};
}

int precise(const std::vector<Num>& pool,Num p,int easy) {
    if(p>pool.size()) return easy;
    int best=0;
    for(Num z:pool) {
        std::vector<Num> stay;
        for(Num v:pool)if(v%p==z%p)stay.push_back(v);
        if(static_cast<int>(stay.size())<=best)continue;
        int earned=0;
        bool odd=true;
        for(Num place=p;;place*=p,odd=!odd) {
            if(stay.size()==1){best=std::max(best,earned+1);break;}
            std::set<Num> digits;
            std::vector<Num> next;
            for(Num v:stay) {
                Num d=v/place%p;
                digits.insert(d);
                if(d==z/place%p)next.push_back(v);
            }
            if(odd && digits.size()<p)
                best=std::max(best,earned+static_cast<int>(stay.size()));
            if(odd)earned+=static_cast<int>(stay.size()-next.size());
            stay.swap(next);
        }
    }
    return best;
}

int main(int argc,char** argv) {
    int limit=argc>1?std::stoi(argv[1]):1048576;
    std::vector<bool> prime(limit+1,true);
    prime[0]=prime[1]=false;
    for(int i=2;i*i<=limit;i++)if(prime[i])
        for(int j=i*i;j<=limit;j+=i)prime[j]=false;
    for(int r:{1,2,3,5,6,7}) {
        auto S=offsets(r,limit);
        std::vector<std::pair<int,int>> table;
        std::vector<unsigned> marks(limit+1,0),counts(limit+1,0);
        for(int p=3;p<=limit;p+=4) if(prime[p]) {
            int peak=0;
            for(Num v:S){
                unsigned k=v%p;
                if(marks[k]!=static_cast<unsigned>(p)){
                    marks[k]=p;counts[k]=0;
                }
                peak=std::max(peak,static_cast<int>(++counts[k]));
            }
            table.push_back({-precise(S,p,peak),p});
        }
        std::sort(table.begin(),table.end());
        unsigned sum=0,k=0;
        while(sum<2*S.size())sum-=table[k++].first;
        std::cout<<r<<' '<<S.size()<<' '<<k<<' '<<sum+table[k-1].first<<' '<<sum<<'\n';
    }
}
