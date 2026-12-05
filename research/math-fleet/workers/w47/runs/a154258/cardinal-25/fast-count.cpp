#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Word = std::uint64_t;
constexpr int words = 32;
using Mask = std::array<Word,words>;
struct Class { Mask mask{}; std::vector<int> ids; };
struct Row { int p; std::vector<Class> classes; };
struct Entry { const Row* row; int capacity; };

struct Search {
    int n, free_hits;
    std::uint64_t nodes=0, cuts=0;
    int hits(const Mask& a,const Class& c) const {
        int count=0;
        if(c.ids.size()<size_t(words/2)) {
            for(int i:c.ids)count+=(a[i/64]>>(i%64))&1;
        }else {
            for(int j=0;j<words;j++)count+=std::popcount(a[j]&c.mask[j]);
        }
        return count;
    }
    Mask without(const Mask& a,const Class& c) const {
        Mask b;
        for(int j=0;j<words;j++)b[j]=a[j]&~c.mask[j];
        return b;
    }
    bool weighted_cut(const Mask& a,int k,const std::vector<Entry>& rows) const {
        struct Weighted { int capacity; const Class* pick; };
        std::vector<int> active;
        std::vector<int> weight(n),load(n),ordered,prefix;
        std::vector<Weighted> ranked;
        for(int i=0;i<n;i++)if((a[i/64]>>(i%64))&1) {
            active.push_back(i);
            weight[i]=256;
        }
        ordered=active;
        prefix.resize(active.size()+1);
        ranked.reserve(rows.size());
        for(int round=0;round<16;++round) {
            ranked.clear();
            for(const Entry& e:rows) {
                const Class* pick=nullptr;
                int best=0;
                for(const Class& c:e.row->classes) {
                    int gain=0;
                    for(int j:c.ids)gain+=weight[j];
                    if(gain>best){best=gain;pick=&c;}
                }
                ranked.push_back({best,pick});
            }
            std::stable_sort(ranked.begin(),ranked.end(),[](const auto& x,const auto& y){return x.capacity>y.capacity;});
            std::sort(ordered.begin(),ordered.end(),[&](int x,int y){return weight[x]!=weight[y]?weight[x]>weight[y]:x<y;});
            for(int j=0;j<int(ordered.size());++j)prefix[j+1]=prefix[j]+weight[ordered[j]];
            const int m=ordered.size(),total=prefix[m];
            int bound=prefix[std::min(m,k*free_hits)],take=0,sum=0;
            for(int j=1;j<=std::min(k,int(ranked.size()));++j) {
                sum+=ranked[j-1].capacity;
                int trial=sum+prefix[std::min(m,(k-j)*free_hits)];
                if(trial>bound){bound=trial;take=j;}
            }
            if(bound<total)return true;
            if(round==0&&100LL*bound>165LL*total)return false;
            std::fill(load.begin(),load.end(),0);
            for(int j=0;j<take;++j) {
                if(ranked[j].pick)
                    for(int i:ranked[j].pick->ids)++load[i];
            }
            for(int j=0;j<std::min(m,(k-take)*free_hits);++j)++load[ordered[j]];
            for(int i:active) {
                if(!load[i])weight[i]=std::min(4096,weight[i]+std::max(1,weight[i]/4));
                else if(load[i]>1)weight[i]=std::max(8,4*weight[i]/(3+load[i]));
            }
        }
        return false;
    }
    bool run(const Mask& active,int count,int k,const std::vector<const Row*>& rows,int depth) {
        ++nodes;
        if(count<=k*free_hits)return true;
        if(k==0)return false;
        std::vector<Entry> live;
        for(const Row* row:rows) {
            int best=free_hits;
            for(const Class& c:row->classes) {
                if(int(c.ids.size())<=best)break;
                best=std::max(best,hits(active,c));
            }
            if(best>free_hits)live.push_back({row,best});
        }
        if(depth<=4&&!live.empty()&&weighted_cut(active,k,live)){++cuts;return false;}
        std::sort(live.begin(),live.end(),[](const Entry& x,const Entry& y){
            return x.capacity!=y.capacity?x.capacity>y.capacity:x.row->p<y.row->p;
        });
        std::vector<int> sums(live.size()+1);
        for(int i=0;i<int(live.size());++i)sums[i+1]=sums[i]+live[i].capacity-free_hits;
        auto bound=[&](int start,int slots) {
            return slots*free_hits+sums[std::min(int(live.size()),start+slots)]-sums[start];
        };
        for(int i=0;i<int(live.size());i++) {
            if(bound(i,k)<count){++cuts;return false;}
            const int need=std::max(free_hits+1,count-bound(i+1,k-1));
            if(live[i].capacity<need)continue;
            std::vector<const Row*> remaining;
            for(int j=i+1;j<int(live.size());j++)remaining.push_back(live[j].row);
            for(const Class& c:live[i].row->classes) {
                if(int(c.ids.size())<need)break;
                int gain=hits(active,c);
                if(gain>=need&&run(without(active,c),count-gain,k-1,remaining,depth+1))return true;
            }
        }
        ++cuts;
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=4)return 2;
    int n,f,r;
    if(!(std::cin>>n>>f>>r)||n<1||n>64*words||f<1||r<0)return 2;
    std::vector<Row> rows(r);
    for(auto& row:rows) {
        int count;
        if(!(std::cin>>row.p>>count)||count<0)return 2;
        row.classes.resize(count);
        int last=n;
        for(auto& c:row.classes) {
            int size;
            if(!(std::cin>>size)||size<=f||size>last)return 2;
            last=size;
            for(int j=0;j<size;j++) {
                int i;
                if(!(std::cin>>i)||i<0||i>=n||(c.mask[i/64]>>(i%64)&1))return 2;
                c.ids.push_back(i);c.mask[i/64]|=Word{1}<<(i%64);
            }
        }
    }
    const int budget=std::stoi(argv[1]);
    const int t=std::stoi(argv[2]),v=std::stoi(argv[3]);
    if(budget<0||budget>40||t<-2||v<-2)return 2;
    std::vector<const Row*> rest;
    Search s{n,f};
    Mask active{};
    for(int i=0;i<n;i++)active[i/64]|=Word{1}<<(i%64);
    int k=budget,count=n;
    for(const auto& row:rows) {
        int j=row.p==3?t:row.p==5?v:-2;
        if(j==-2){rest.push_back(&row);continue;}
        if(j==-1)continue;
        if(j>=int(row.classes.size())||k==0)return 2;
        const auto& c=row.classes[j];
        count-=s.hits(active,c);active=s.without(active,c);--k;
    }
    bool ok=s.run(active,count,k,rest,0);
    std::cout<<budget<<" "<<t<<" "<<v<<" "<<ok<<" "<<s.nodes<<" "<<s.cuts<<"\n";
}
