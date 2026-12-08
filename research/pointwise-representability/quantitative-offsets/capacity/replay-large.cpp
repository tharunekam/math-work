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
#include <string>
#include <unordered_map>
#include <unordered_set>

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

int main() {
    const Num limit=160000000000ULL;
    std::vector<int> small;
    std::vector<bool> keep(400001,true);
    for(int p=2;p<=400000;++p) if(keep[p]) {
        small.push_back(p);
        if(static_cast<Num>(p)*p<=400000)
            for(int q=p*p;q<=400000;q+=p)keep[q]=false;
    }
    for(int r:{1,2,3,5,6,7}) {
        auto S=offsets(r,limit);
        std::unordered_map<Num,int> diffs,edges;
        for(size_t i=0;i<S.size();++i)
            for(size_t j=0;j<i;++j)++diffs[S[i]-S[j]];
        for(auto [diff,freq]:diffs){
            Num g=diff;
            for(int p:small) {
                if(static_cast<Num>(p)*p>g)break;
                if(g%p)continue;
                if(p%4==3)edges[p]+=freq;
                do {g/=p;} while(g%p==0);
            }
            if(g%4==3)edges[g]+=freq;
        }
        std::vector<std::pair<int,Num>> table;
        for(auto [p,k]:edges) if(k>=3){
            std::unordered_map<Num,int> counts;
            int peak=0;
            for(Num s:S)peak=std::max(peak,++counts[s%p]);
            if(peak>=3)table.push_back({-precise(S,p,peak),p});
        }
        std::sort(table.begin(),table.end());
        unsigned sum=0,k=0;
        while(sum<2*S.size())sum-=table[k++].first;
        assert(-table[k-1].first>=3);
        std::cout<<r<<' '<<S.size()<<' '<<k<<' '<<sum+table[k-1].first<<' '<<sum<<'\n';
    }
}
