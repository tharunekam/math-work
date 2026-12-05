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
    max_depth=max(max_depth,depth);
    if(alive.empty())return true;
    if(remaining.empty())return false;
    vector<int> caps(remaining.size());
    vector<int> hist(max_prime,0),pivhist;
    int best=-1,pivot=-1,sum=0;
    for(unsigned k=0;k<remaining.size();++k){
        int j=remaining[k],p=primes[j],bestcap=0;
        fill(hist.begin(),hist.begin()+p,0);
        for(auto i:alive)++hist[residues[j][i]];
        bestcap=*max_element(hist.begin(),hist.begin()+p);
        caps[k]=bestcap;
        sum+=bestcap;
        if(bestcap>best){
            best=bestcap;pivot=k;
            pivhist.assign(hist.begin(),hist.begin()+p);
        }
    }
    if(sum<int(alive.size())){++capacity_cuts;return false;}
    int j=remaining[pivot];
    vector<int> next=remaining;
    next.erase(next.begin()+pivot);
    // Every complete cover uses a class with at least this many hits at the pivot.
    int threshold=max(1,int(alive.size())-(sum-best));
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
    if(argc!=6)return 2;
    const int n=stoi(argv[1]),par=stoi(argv[2]);
    state=stoull(argv[3]); const auto seed=state;
    const string file=argv[4]; const int period=stoi(argv[5]);
    if(n<1 || n>1000000 || (par!=0 && par!=1) || period<6 || period>1000000000)return 2;
    int p; ifstream in(file);while(in>>p){if(p<3||p>=max_prime)return 2;primes.push_back(p);}
    if(primes.empty())return 2;
    vector<pair<int,int>> pairs;
    while(int(pairs.size())<n){
        int s=2+next_random()%period, t=2+next_random()%period;
        bool os=s%3!=0,ot=t%3!=0;
        if(!(os||ot)||int(os!=ot)==par)continue;
        if(!par && (s%6==2 || s%6==4) && t%6==0)continue;
        pairs.emplace_back(s,t);
    }
    for(int q:primes){
        auto f=fib_mod(q);Row v;v.reserve(n);
        for(auto [s,t]:pairs){int b=f[t%f.size()];v.push_back((f[s%f.size()]+b*b)%q);}
        residues.push_back(move(v));
    }
    vector<int> alive(n),remaining(primes.size());
    iota(alive.begin(),alive.end(),0);iota(remaining.begin(),remaining.end(),0);
    bool feasible=search(alive,remaining,0);
    cout<<"pairs="<<n<<" parity="<<par<<" seed="<<seed<<" span="<<period<<" primes="<<primes.size()
        <<" cover="<<feasible<<" nodes="<<nodes<<" capacity_cuts="<<capacity_cuts<<" depth="<<max_depth<<'\n';
}
