#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Row { int width; std::vector<int> label; };
struct Search {
    const std::vector<Row>& rows;
    int slots;
    std::uint64_t nodes=0,cuts=0,limit;
    bool visit(const std::vector<int>& live,const std::vector<int>& remaining) {
        if(++nodes>limit)throw std::overflow_error("node limit");
        if(int(live.size())<=slots)return true;
        if(remaining.empty())return false;
        std::vector<int> weight(live.size(),256),load(live.size()),order(live.size());
        std::iota(order.begin(),order.end(),0);
        std::vector<int> pivot_hist;
        int pivot=-1;
        std::int64_t sum=0,best=0,total=0;
        for(int round=0;round<16;round++) {
            std::fill(load.begin(),load.end(),0);
            total=std::accumulate(weight.begin(),weight.end(),std::int64_t{});
            sum=0;best=0;
            std::partial_sort(order.begin(),order.begin()+slots,order.end(),[&](int a,int b){
                return weight[a]!=weight[b]?weight[a]>weight[b]:a<b;
            });
            for(int i=0;i<slots;i++){sum+=weight[order[i]];++load[order[i]];}
            for(int j:remaining) {
                const auto& row=rows[j];
                std::vector<int> hist(row.width);
                for(int t=0;t<int(live.size());++t)hist[row.label[live[t]]]+=weight[t];
                int choice=std::max_element(hist.begin(),hist.end())-hist.begin();
                int cap=hist[choice];
                sum+=cap;
                for(int t=0;t<int(live.size());++t)load[t]+=(row.label[live[t]]==choice);
                if(cap>best){best=cap;pivot=j;pivot_hist=std::move(hist);}
            }
            if(sum<total){++cuts;return false;}
            if(round==15||(round==0&&sum>2*total))break;
            for(int t=0;t<int(live.size());++t){
                if(!load[t])weight[t]=std::min(4096,weight[t]+std::max(1,weight[t]/4));
                else if(load[t]>1)weight[t]=std::max(4,4*weight[t]/(3+load[t]));
            }
        }
        auto need=std::max<std::int64_t>(1,total-(sum-best));
        auto remaining_next=remaining;
        remaining_next.erase(std::find(remaining_next.begin(),remaining_next.end(),pivot));
        std::vector<int> choices;
        for(int i=0;i<int(pivot_hist.size());i++)if(pivot_hist[i]>=need)choices.push_back(i);
        std::sort(choices.begin(),choices.end(),[&](int a,int b){
            return pivot_hist[a]!=pivot_hist[b]?pivot_hist[a]>pivot_hist[b]:a<b;
        });
        for(int c:choices) {
            std::vector<int> next;
            for(int i:live)if(rows[pivot].label[i]!=c)next.push_back(i);
            if(visit(next,remaining_next))return true;
        }
        return false;
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    int n,r,h;
    if(!(std::cin>>n>>r>>h)||n<=0||n>100000||r<0||r>10000||h<0)return 2;
    std::vector<Row> rows(r);
    for(auto& row:rows){
        if(!(std::cin>>row.width)||row.width<1||row.width>n)return 2;
        row.label.resize(n);
        for(int& v:row.label)if(!(std::cin>>v)||v<0||v>=row.width)return 2;
    }
    std::vector<int> live(n),remaining(r);
    std::iota(live.begin(),live.end(),0);std::iota(remaining.begin(),remaining.end(),0);
    Search search{rows,h,0,0,std::stoull(argv[1])};
    int ok=-1;
    try { ok=search.visit(live,remaining); }catch(const std::overflow_error&){}
    std::cout<<ok<<" "<<search.nodes<<" "<<search.cuts<<"\n";
}
