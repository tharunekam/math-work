// Reconstruct a branching tree for a finite red-3/blue-15 progression problem.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=218;
struct Window { array<int,15> cells; int sum; };
vector<Window> windows;
int probes=0;
array<vector<int>,N> contains;
struct State {
    array<signed char,N> col{};
    array<uint8_t,1700> missing{};
    array<int16_t,1700> leftSum{};
    array<uint8_t,1700> redIn{};
    array<uint8_t,N> reds{};
    int nr=0,nb=0;
    State() {
        for (size_t k=0;k<windows.size();k++) { missing[k]=15;leftSum[k]=windows[k].sum; }
    }
    bool set(int i,int value) {
        if(i<0||i>=N)return true;
        if(col[i])return col[i]==value;
        col[i]=value;
        if (value==1) {
            for(int w:contains[i])++redIn[w];
            int prior=nr;reds[nr++]=i;
            for(int j=0;j<prior;j++) {
                int x=reds[j];
                if (!set(2*x-i,-1) || !set(2*i-x,-1))return false;
                if(!((x+i)&1) && !set((x+i)/2,-1))return false;
            }
        } else {
            ++nb;
            for(int w:contains[i]) {
                if (redIn[w])continue;
                --missing[w];leftSum[w]-=i;
                if(missing[w]==1 && !set(leftSum[w],1))return false;
                if(missing[w]==0)return false;
            }
        }
        return true;
    }
    int branch() const {
        array<unsigned,N> blueScore{};
        for(size_t j=0;j<windows.size();j++)if(!redIn[j]&&missing[j]<=8){
            unsigned weight=1u<<((8-missing[j])*2);
            for(int x:windows[j].cells)if(!col[x])blueScore[x]+=weight;
        }
        array<pair<uint64_t,int>,N> ranked; int nRanked=0;
        int best=-1;uint64_t bestScore=0;
        for(int x=0;x<N;x++)if(!col[x]){
            int redScore=0;
            for(int k=0;k<nr;k++){
                int r=reds[k],v=2*x-r,u=2*r-x;
                redScore+=(v>=0&&v<N&&!col[v]);redScore+=(u>=0&&u<N&&!col[u]);redScore+=(!((x+r)&1)&&!col[(x+r)/2]);
            }
            uint64_t score=uint64_t(4+redScore)*uint64_t(4+redScore)*uint64_t(10+blueScore[x]);
            if(best<0||score>bestScore){ best=x;bestScore=score; }
            if(probes)ranked[nRanked++]={score,x};
        }
        if(!probes||nRanked<2)return best;
        int lim=min(probes,nRanked);
        partial_sort(ranked.begin(),ranked.begin()+lim,ranked.begin()+nRanked,greater<pair<uint64_t,int>>());
        uint64_t hi=0;
        for(int i=0;i<lim;i++) {
            int x=ranked[i].second;State red=*this,blue=*this;
            bool a=red.set(x,1),b=blue.set(x,-1);
            auto impact=[&](const State &w,bool live){return !live?30000:2+4*(w.nr-nr)+(w.nb-nb);};
            uint64_t score=uint64_t(impact(red,a))*impact(blue,b);
            if(score>hi){hi=score;best=x;}
        }
        return best;
    }
};
long long countNodes=0,maxNodes=0; vector<uint8_t> decisions;
void solve(const State& s,int depth){
    if(++countNodes>maxNodes)throw runtime_error("node budget");
    if(countNodes%100000==0)cerr<<"nodes "<<countNodes<<" depth "<<depth<<'\n';
    int i=s.branch();if(i<0)throw runtime_error("unexpected satisfying colouring");
    decisions.push_back(i);
    for(int b:{1,-1}){State next=s;if(next.set(i,b))solve(next,depth+1);else decisions.push_back(255);}
}
int main(int argc,char**argv){
    if(argc!=4&&argc!=5){cerr<<"usage: branch_fixture UNITS OUTPUT MAX_NODES\n";return 1;}
    for(int d=1;d*14<N;d++)for(int a=0;a+14*d<N;a++){
        Window w{};for(int k=0;k<15;k++){int x=a+k*d;w.cells[k]=x;w.sum+=x;contains[x].push_back(windows.size());}windows.push_back(w);
    }
    if(windows.size()>1700)throw runtime_error("window count");
    State s;ifstream units(argv[1]);int i,c;while(units>>i>>c)if(!s.set(i,c))throw runtime_error("root closed");
    if(argc==5)probes=stoi(argv[4]);
    maxNodes=stoll(argv[3]);solve(s,0);ofstream out(argv[2],ios::binary);out.write((const char*)decisions.data(),decisions.size());
    cout<<"tree internal "<<countNodes<<" entries "<<decisions.size()<<'\n';
}
