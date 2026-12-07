#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
using Bits = __uint128_t;

void require(bool value,const char* message) { if(!value) throw runtime_error(message); }
int pop(Bits x) { return popcount(uint64_t(x))+popcount(uint64_t(x>>64)); }
struct Hash {
    size_t operator()(Bits x) const { return uint64_t(x) ^ (uint64_t(x>>64)*0x9e3779b97f4a7c15ULL); }
};
using Points=set<int>;
bool prime(int n) {
    if(n<3 || n%2==0) return false;
    for(int d=3;d*d<=n;d+=2) if(n%d==0) return false;
    return true;
}
struct Verify {
    int width,par;
    Bits full;
    const Points &rectangle,&squares,&row;
    vector<Bits> masks;
    vector<vector<int>> options;
    vector<int> order;
    array<unordered_set<Bits,Hash>,8> missed;
    set<vector<int>> solutions;
    long long nodes=0;
    Verify(int width,int par,const Points &r,const Points &sq,const Points &f):
        width(width),par(par),full(width==128?~Bits(0):(Bits(1)<<width)-1),
        rectangle(r),squares(sq),row(f),options(width),order(width) {
        map<int,Bits> anchors;
        for(int site=0;site<width;site++) for(int h:r) if(((h-site)%2+2)%2==par)
            anchors[h-site]|=Bits(1)<<site;
        set<Bits> distinct;
        for(auto [a,bits]:anchors) distinct.insert(bits);
        vector<Bits> sorted(distinct.begin(),distinct.end());
        stable_sort(sorted.begin(),sorted.end(),[](Bits a,Bits b){return pop(a)>pop(b);});
        for(Bits x:sorted)
            if(none_of(masks.begin(),masks.end(),[x](Bits y){return (x&~y)==0;})) masks.push_back(x);
        for(int j=0;j<width;j++)for(int i=0;i<(int)masks.size();i++)
            if(masks[i]&(Bits(1)<<j)) options[j].push_back(i);
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return options[a].size()<options[b].size();});
    }
    int pivot(Bits u) const {
        for(int b:order)if(u&(Bits(1)<<b)) return b;
        throw runtime_error("empty pivot");
    }
    bool search(Bits u,int k,vector<int>& chosen) {
        nodes++;
        if(!u) {
            auto ids=chosen;sort(ids.begin(),ids.end());
            require(ids.size()==7 && adjacent_find(ids.begin(),ids.end())==ids.end(),"at most six suffice");
            solutions.insert(ids);
            return true;
        }
        if(!k || missed[k].contains(u)) return false;
        bool found=false;
        const auto &choices=options[pivot(u)];
        if(k>2) {
            array<int,7> best{};
            for(Bits b:masks) {
                int gain=pop(b&u);
                for(int i=0;i<k;i++) if(gain>best[i]) swap(gain,best[i]);
            }
            if(accumulate(best.begin(),best.end(),0)<pop(u)) {
                if(missed[k].size()<150000)missed[k].insert(u);
                return false;
            }
        }
        for(int id:choices) {
            Bits remain=u&~masks[id];
            if(k==1 && remain)continue;
            chosen.push_back(id);
            if(k==2 && remain) {
                for(int z:options[pivot(remain)]) if(!(remain&~masks[z])) {
                    chosen.push_back(z); search(0,0,chosen); chosen.pop_back(); found=true;
                }
            } else if(search(remain,k-1,chosen))found=true;
            chosen.pop_back();
        }
        if(!found && missed[k].size()<150000)missed[k].insert(u);
        return found;
    }
    vector<int> anchors(const Points &set,Bits required) const {
        int p=pivot(required);
        vector<int> out;
        for(int h:set) {
            int a=h-p;
            bool fits=true;
            for(int j=0;j<width && fits;j++) if((required&(Bits(1)<<j)) && !set.contains(a+j)) fits=false;
            if(fits)out.push_back(a);
        }
        return out;
    }
    void check(){
        vector<int> chosen;require(search(full,7,chosen),"missing normalized configuration");
        cout<<"width="<<width<<" anchor_parity="<<par<<" maximal_masks="<<masks.size()
            <<" winning_configurations="<<solutions.size()<<" nodes="<<nodes<<'\n';
        set<vector<int>> exact_tuples;
        set<pair<int,vector<int>>> blocks;
        for(const auto& ids:solutions){
            vector<vector<int>> assignments(1);
            for(int i:ids){
                Bits other=0;for(int j:ids)if(j!=i)other|=masks[j];
                Bits req=full&~other;
                require(pop(req)>=2,"small exclusive set");
                require(anchors(squares,req).empty() && anchors(row,req).empty(),"unbounded shift family remains");
                auto finite=anchors(rectangle,req);
                erase_if(finite,[&](int a){return (a%2+2)%2!=par;});
                require(!finite.empty(),"missing anchor");
                vector<vector<int>> next;
                for(const auto& prefix:assignments)for(int a:finite){
                    auto extension=prefix;extension.push_back(a);next.push_back(extension);
                }
                assignments.swap(next);
            }
            for(auto actual:assignments){
            sort(actual.begin(),actual.end());
            if(adjacent_find(actual.begin(),actual.end())!=actual.end())continue;
            bool fits=true;
            for(int j=0;j<width && fits;j++)
                fits=any_of(actual.begin(),actual.end(),[&](int a){return rectangle.contains(a+j);});
            if(!fits||!exact_tuples.insert(actual).second)continue;
            int q=0;
            for(int d:{3,5,7}) {
                set<int> mod;
                for(int a:actual)mod.insert((a%d+d)%d);
                if((int)mod.size()==d) {q=d;break;}
            }
            require(q!=0,"admissible constellation");
            for(int a:actual) {
                int start=a+q;
                if(start>=5 && all_of(actual.begin(),actual.end(),[start](int v){return prime(start-v);})) {
                    vector<int> ps;
                    for(int v:actual)ps.push_back(start-v);
                    sort(ps.begin(),ps.end());
                    blocks.emplace(start,ps);
                }
            }
            cout<<"q="<<q<<" anchors";
            for(int a:actual)cout<<' '<<a;
            cout<<'\n';
            }
        }
        cout<<"anchor_tuples="<<exact_tuples.size()<<" prime_realizations="<<blocks.size()<<'\n'<<flush;
        if(width==127 && par==0){
            require(blocks.size()==1,"unexpected extremal blocks");
            auto [start,ps]=*blocks.begin();
            require(start==7 && ps==vector<int>({5,11,17,47,53,59,83}),"different extremal primes");
        }else require(blocks.empty(),"prime cover survives");
    }
};
int main() {
    vector<int> f{0,1};
    while(f.size()<33) f.push_back(f.back()+f[f.size()-2]);
    Points rectangle,squares,row{0};
    for(int t=2;t<=16;t++) {
        squares.insert(f[t]*f[t]);
        for(int s=2;s<=32;s++) if(s%3 || t%3) rectangle.insert(f[s]+f[t]*f[t]);
    }
    for(int s=2;s<=14;s++)row.insert(f[s]);
    require(rectangle.size()==394,"wrong rectangle");
    for(int p:{0,1})Verify(128,p,rectangle,squares,row).check();
    for(int p:{5,11,17,47,53,59,83})require(prime(p),"nonprime summand");
    for(int n=7;n<=133;n++){
        bool hit=false;for(int p:{5,11,17,47,53,59,83})hit|=rectangle.contains(n-p);
        require(hit,"missing positive witness");
    }
    cout<<"maximum=127 on [7,133]\n"<<flush;
    Verify(127,0,rectangle,squares,row).check();
    Verify(127,1,rectangle,squares,row).check();
    cout<<"even_start_maximum=126 on [8,133]\n";
}
