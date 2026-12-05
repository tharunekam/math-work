#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
static constexpr int max_prime=8192;
using Row=vector<unsigned short>;
vector<int> primes;
vector<Row> residues;
uint64_t nodes=0, capacity_cuts=0;
int max_depth=0;
int weighted_iters=18;
int global_cap, block_cap, block_count;
vector<int> block_id;
uint64_t dual_cuts=0;
uint64_t state;
uint64_t next_random(){
    state+=0x9e3779b97f4a7c15ULL;
    uint64_t z=state;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
vector<int> fib_mod(int p){
    vector<int> a;
    int x=0,y=1;
    do{ a.push_back(x);int z=(x+y)%p;x=y;y=z;}while(x||y!=1);
    return a;
}
bool search(const vector<int>& alive,const vector<int>& remaining,int depth){
    ++nodes;
    if(nodes%100000==0) cerr<<"visited "<<nodes<<" cuts "<<capacity_cuts<<" weighted cuts "<<dual_cuts<<char(10);
    max_depth=max(max_depth,depth);
    vector<int> per_block(block_count,0);
    for(int i:alive) ++per_block[block_id[i]];
    int unmet=0;
    for(int count:per_block) unmet+=max(0,count-block_cap);
    if(unmet<=global_cap)return true;
    if(remaining.empty())return false;
    const int size=int(alive.size());
    vector<int64_t> hist(max_prime),pivhist;
    int pivot=-1;
    int64_t best=-1,sum=0;
    int64_t total_weight=size;
    vector<int> weights(size,1),load(size,0);
    const bool optimize=depth>=2 && size>=100;
    const int iterations=optimize ? weighted_iters+1 : 1;
    for(int it=0;it<iterations;++it){
        best=-1;sum=0;
        fill(load.begin(),load.end(),0);
        for(unsigned k=0;k<remaining.size();++k){
            const int j=remaining[k],p=primes[j];
            fill(hist.begin(),hist.begin()+p,0);
            const auto& res=residues[j];
            for(int t=0;t<size;++t)hist[res[alive[t]]]+=weights[t];
            const int peak=max_element(hist.begin(),hist.begin()+p)-hist.begin();
            const int64_t cap=hist[peak];
            sum+=cap;
            if(optimize){
                for(int t=0;t<size;++t)load[t]+=(res[alive[t]]==peak);
            }
            if(cap>best){
                best=cap;pivot=k;
                pivhist.assign(hist.begin(),hist.begin()+p);
            }
        }
        if(block_cap){
            vector<array<int,6>> top(block_count,array<int,6>{});
            for(int i=0;i<size;++i){
                int w=weights[i];
                auto& slot=top[block_id[alive[i]]];
                for(int k=0;k<block_cap;++k) if(w>slot[k]) swap(w,slot[k]);
            }
            for(const auto& slot:top) for(int k=0;k<block_cap;++k) sum+=slot[k];
        }
        if(global_cap){
            auto sorted=weights;
            nth_element(sorted.begin(),sorted.begin()+global_cap,sorted.end(),greater<int>());
            sum+=accumulate(sorted.begin(),sorted.begin()+global_cap,int64_t{0});
        }
        if(sum<total_weight){++capacity_cuts;dual_cuts+=(it>0);return false;}
        // Work only on nearly prunable nodes. All pruning uses exact integer weights.
        if(it+1==iterations || (!it && sum>total_weight*2))break;
        int high=*max_element(weights.begin(),weights.end());
        total_weight=0;
        for(int t=0;t<size;++t){
            int w=weights[t];
            if(!it)w=256;
            if(load[t]==0)w+=max(1,w/5);
            if(load[t]>1)w=max(1,(w*5)/(5+load[t]-1));
            if(high>9000)w=max(1,w/2);
            total_weight+=weights[t]=w;
        }
    }
    int j=remaining[pivot];
    vector<int> next=remaining;
    next.erase(next.begin()+pivot);
    // Every complete cover uses a class with at least this many hits at the pivot.
    int64_t threshold=max<int64_t>(1,total_weight-(sum-best));
    vector<int> child; child.reserve(alive.size());
    for(int r=0;r<primes[j];++r){
        if(pivhist[r]<threshold)continue;
        child.clear();
        for(int i:alive)if(residues[j][i]!=r)child.push_back(i);
        if(search(child,next,depth+1))return true;
    }
    // If the pivot residue covers no rows it is dominated by any nonempty class.
    return false;
}
int main(int argc,char**argv){
    if(argc!=10)return 2;
    const int width=stoi(argv[7]);
    block_cap=stoi(argv[8]); global_cap=stoi(argv[9]);
    if(block_cap<0 || block_cap>6 || global_cap<0 || width<2 || width>10000)return 2;
    weighted_iters=stoi(argv[6]); if(weighted_iters<0||weighted_iters>300)return 2;
    const int n=stoi(argv[1]),par=stoi(argv[2]);
    state=stoull(argv[3]); const auto seed=state;
    const string file=argv[4]; const int period=stoi(argv[5]);
    if(n<1 || n>1000000 || (par!=0 && par!=1) || period<6 || period>1000000000)return 2;
    int p; ifstream in(file);while(in>>p){if(p<3||p>=max_prime)return 2;primes.push_back(p);}
    if(primes.empty())return 2;
    vector<pair<int,int>> pairs;
    block_count=n;
    for(int block=0;block<block_count;++block){
        int start=2+next_random()%period, t=2+next_random()%period;
        for(int step=0;step<width;step+=2){
            int s=start+step;
            bool os=s%3!=0, ot=t%3!=0;
            if(!(os||ot)||int(os!=ot)==par)continue;
            pairs.emplace_back(s,t);block_id.push_back(block);
        }
    }
    int row_count=pairs.size();
    for(int q:primes){
        auto f=fib_mod(q);Row v;v.reserve(n);
        for(auto [s,t]:pairs){int b=f[t%f.size()];v.push_back((f[s%f.size()]+b*b)%q);}
        residues.push_back(move(v));
    }
    vector<int> alive(row_count),remaining(primes.size());
    iota(alive.begin(),alive.end(),0);iota(remaining.begin(),remaining.end(),0);
    bool feasible=search(alive,remaining,0);
    cout<<"blocks="<<block_count<<" width="<<width<<" local="<<block_cap<<" global="<<global_cap<<" pairs="<<row_count<<" parity="<<par<<" seed="<<seed<<" span="<<period<<" primes="<<primes.size()
        <<" cover="<<feasible<<" nodes="<<nodes<<" capacity_cuts="<<capacity_cuts<<" weighted_cuts="<<dual_cuts<<" depth="<<max_depth<<'\n';
}
