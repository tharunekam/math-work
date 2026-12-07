#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask=unsigned;
#ifndef NUM_POINTS
#define NUM_POINTS 12
#endif
constexpr int N=NUM_POINTS;
constexpr Mask full=(1u<<N)-1;
using Rows=std::array<Mask,N>;
int first(Mask x){return std::countr_zero(x);}
int num(Mask x){return std::popcount(x);}
int value(int d){return d*(d-1)/2;}
struct State{Rows allow{},must{};};
struct Search{
    std::array<Rows,N> incompatible{};
    std::array<std::vector<Mask>,N> opt;
    std::uint64_t count=0,nodes=0;
    int index, bound, minArcs, maxSupport;
    std::vector<std::array<int,3>> missing;
    int totalHoles;
    std::array<Mask, N> bestRows{};
    std::array<int, N> missingDegree{};
    std::ostream& output;
    Search(const std::string& word,int ix,int holes,int arcs,int support,std::ostream& o):
        index(ix),minArcs(arcs),maxSupport(support),totalHoles(holes),output(o){
        size_t at=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
            if(word.at(at++)=='0'){missing.push_back({i,j,k});missingDegree[i]++;missingDegree[j]++;missingDegree[k]++;continue;}
            incompatible[i][j]|=1u<<k; incompatible[i][k]|=1u<<j;
            incompatible[j][i]|=1u<<k; incompatible[j][k]|=1u<<i;
            incompatible[k][i]|=1u<<j; incompatible[k][j]|=1u<<i;
        }
        bound=static_cast<int>(missing.size())-holes;
        if(at!=word.size())throw std::runtime_error("length");
        for(int i=0;i<N;i++){
            opt[i].resize(full+1);
            for(Mask s=1;s<=full;s++){
                int j=first(s);Mask rest=s&(s-1);
                Mask a=opt[i][rest], b=j==i?0:((1u<<j)|opt[i][rest&~incompatible[i][j]]);
                opt[i][s]=num(a)>=num(b)?a:b;
            }
        }
    }
    void require(State& s,int i,int j){
        s.must[i]|=1u<<j;
        s.allow[i]&=~((1u<<j)|incompatible[i][j]);
        s.allow[j]&=~(1u<<i);
    }
    bool force(State& s,int i,int j){
        if(s.must[i]>>j&1)return true;
        if(!(s.allow[i]>>j&1))return false;
        require(s,i,j);return true;
    }
    bool possible(const State& s,int i,int j,int k){
        Mask dest=s.must[i]|s.allow[i];
        return (dest>>j&1)&&(dest>>k&1)&&!(incompatible[i][j]>>k&1);
    }
    bool visit(const State& s){
        ++nodes;Rows r{};int sum=0;
        for(int i=0;i<N;i++){r[i]=s.must[i]|opt[i][s.allow[i]];sum+=value(num(r[i]));}
        int A=0;
        for(Mask a:r)A+=num(a);
        if(sum<bound||A<minArcs)return false;
        Mask forcedSupport=0;
        int forcedH=0;
        for(auto [i,j,k]:missing){
            if(possible(s,i,j,k)||possible(s,j,i,k)||possible(s,k,i,j))continue;
            forcedSupport|=(1u<<i)|(1u<<j)|(1u<<k);forcedH++;
        }
        if(forcedH>totalHoles||num(forcedSupport)>maxSupport)return false;
        // A hole-isolated colour must have a fork on every incident
        // missing triple. Bound the incident forks contributed by each
        // row separately while forcing this colour to be its destination.
        for(int v=0;v<N;v++){
            if(forcedSupport>>v&1)continue;
            int cover=value(num(r[v]));
            for(int i=0;i<N&&cover<missingDegree[v];i++){
                if(i==v)continue;
                if(s.must[i]>>v&1){cover+=num(r[i])-1;continue;}
                if(!(s.allow[i]>>v&1))continue;
                auto a=s.allow[i]&~((1u<<v)|incompatible[i][v]);
                cover+=num(s.must[i])+num(opt[i][a]);
            }
            if(cover<missingDegree[v])forcedSupport|=1u<<v;
        }
        if(num(forcedSupport)>maxSupport)return false;
        int pi=-1,pj=-1,rank=-1;
        for(int i=0;i<N;i++)for(Mask t=r[i]&(~0u<<(i+1));t;t&=t-1){
            int j=first(t);if(!(r[j]>>i&1))continue;
            int d1=num(r[i])-num(s.must[i]|opt[i][s.allow[i]&~(1u<<j)]);
            int d2=num(r[j])-num(s.must[j]|opt[j][s.allow[j]&~(1u<<i)]);
            int weight=100*(d1&&d2)+10*(d1+d2)+num(r[i])+num(r[j]);
            if(weight>rank){pi=i;pj=j;rank=weight;}
        }
        if(pi>=0){
            State out=s;out.allow[pi]&=~(1u<<pj);if(visit(out))return true;
            State in=s;require(in,pi,pj);return visit(in);
        }
        // A feasible completion must turn at least one triple of this
        // overlarge-support witness into a fork. Any one of its three
        // centres is tried, and every successful branch fixes a new arc.
        Mask seen=forcedSupport;
        std::vector<std::array<int,3>> witness;
        for(auto tr:missing){
            auto [i,j,k]=tr;
            if(((r[i]>>j&1)&&(r[i]>>k&1))||((r[j]>>i&1)&&(r[j]>>k&1))||
               ((r[k]>>i&1)&&(r[k]>>j&1)))continue;
            Mask ids=(1u<<i)|(1u<<j)|(1u<<k);
            if(!(ids&~seen))continue;
            seen|=ids;witness.push_back(tr);if(num(seen)>maxSupport)break;
        }
        if(num(seen)<=maxSupport){bestRows=r;return true;}
        for(auto tr:witness){
            for(int x=0;x<3;x++){
                int i=tr[x],j=tr[(x+1)%3],k=tr[(x+2)%3];
                State q=s;
                if(force(q,i,j)&&force(q,i,k)&&visit(q))return true;
            }
        }
        return false;
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 2;
    int h=std::stoi(argv[1]),a=std::stoi(argv[2]),sup=std::stoi(argv[3]);
    std::string word;
    std::uint64_t count=0,passed=0,nodes=0;
    while(std::getline(std::cin,word)){
        Search f(word,count,h,a,sup,std::cout);State s;
        for(int i=0;i<N;i++)s.allow[i]=full^(1u<<i);
        if(f.visit(s)){
            passed++;
            std::cout<<word;
            for(auto x:f.bestRows)std::cout<<' '<<x;
            std::cout<<'\n';
        }
        count++;nodes+=f.nodes;
    }
    std::cerr<<"input="<<count<<" feasible="<<passed<<" nodes="<<nodes<<"\n";
}
