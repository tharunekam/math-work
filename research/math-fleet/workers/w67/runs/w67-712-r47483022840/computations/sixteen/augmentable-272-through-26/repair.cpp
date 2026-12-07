#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask=unsigned;
constexpr int N=15;
constexpr Mask full=(1u<<N)-1;
using Rows=std::array<Mask,N>;
int first(Mask x){return std::countr_zero(x);}
int num(Mask x){return std::popcount(x);}
int value(int d){return d*(d-1)/2;}
struct State{Rows allow{},must{};};
struct Search{
    std::array<Rows,N> incompatible{};
    std::array<std::vector<Mask>,N> opt;
    std::uint64_t count=0,nodes=0, eligible=0;
    std::array<std::array<std::uint64_t,90>,27> results{};
    std::array<Rows,27*90> example{};
    std::array<std::array<int,3>,27*90> marked{};
    std::array<std::array<unsigned char,16>,455> minima{};
    int edgeIndex[N][N][N]={};
    int index, bound;
    std::ostream& output;
    Search(const std::string& word,int ix,int q,std::ostream& o):index(ix),bound(q),output(o){
        size_t at=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
            edgeIndex[i][j][k]=edgeIndex[i][k][j]=edgeIndex[j][i][k]=edgeIndex[j][k][i]=edgeIndex[k][i][j]=edgeIndex[k][j][i]=at;
            if(word.at(at++)=='0')continue;
            incompatible[i][j]|=1u<<k; incompatible[i][k]|=1u<<j;
            incompatible[j][i]|=1u<<k; incompatible[j][k]|=1u<<i;
            incompatible[k][i]|=1u<<j; incompatible[k][j]|=1u<<i;
        }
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
    void visit(const State& s){
        ++nodes;Rows r{};int sum=0,arcs=0;
        for(int i=0;i<N;i++){r[i]=s.must[i]|opt[i][s.allow[i]];sum+=value(num(r[i]));arcs+=num(r[i]);}
        if(sum<bound || arcs<74)return;
        int pi=-1,pj=-1,rank=-1;
        for(int i=0;i<N;i++)for(Mask t=r[i]&(~0u<<(i+1));t;t&=t-1){
            int j=first(t);if(!(r[j]>>i&1))continue;
            int d1=num(r[i])-num(s.must[i]|opt[i][s.allow[i]&~(1u<<j)]);
            int d2=num(r[j])-num(s.must[j]|opt[j][s.allow[j]&~(1u<<i)]);
            int weight=100*(d1&&d2)+10*(d1+d2)+num(r[i])+num(r[j]);
            if(weight>rank){pi=i;pj=j;rank=weight;}
        }
        if(pi>=0){
            State out=s;out.allow[pi]&=~(1u<<pj);visit(out);
            State in=s;require(in,pi,pj);visit(in);return;
        }
        ++count;
        int before=182-sum, afterArcs=arcs+1;
        bool pass=false;
        for(int i=0;i<N;i++){
            int h=before-num(r[i])+1;
            if(h>26)continue;
            if(h<22 || afterArcs<75 || afterArcs>=90)throw std::runtime_error("impossible repair score");
            for(Mask todo=full&~(r[i]|(1u<<i));todo;todo&=todo-1){
                int j=first(todo);
                if(r[j]>>i&1)continue;
                Mask conflict=r[i]&incompatible[i][j];
                if(num(conflict)!=1)continue;
                int k=first(conflict),slot=h*90+afterArcs;
                if(!results[h][afterArcs]++){
                    marked[slot]={i,j,k};example[slot]=r;example[slot][i]|=1u<<j;
                }
                int code=edgeIndex[i][j][k],bin=afterArcs-75;
                minima[code][bin]=std::max<int>(minima[code][bin],27-h);
                pass=true;
            }
        }
        if(pass)eligible++;
        // Each alternative has a unique first unfixed ordered arc on which
        // it differs from this maximum solution. Pin its preceding bits.
        State prefix=s;
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            if(!(prefix.allow[i]>>j&1))continue;
            State other=prefix;
            if(r[i]>>j&1){other.allow[i]&=~(1u<<j);require(prefix,i,j);}
            else{require(other,i,j);prefix.allow[i]&=~(1u<<j);}
            visit(other);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int bound=std::stoi(argv[1]),index=0;std::string w;
    std::ofstream rows(argv[2]);if(!rows)return 4;rows.exceptions(std::ios::failbit|std::ios::badbit);std::cout.exceptions(std::ios::failbit|std::ios::badbit);
    std::cout<<"class\tnodes\torientations\tpreimages\n";
    while(std::getline(std::cin,w)){
        Search f(w,index,bound,rows);State s;
        for(int i=0;i<N;i++)s.allow[i]=full^(1u<<i);
        f.visit(s);
        std::cout<<index<<'\t'<<f.nodes<<'\t'<<f.count<<'\t'<<f.eligible<<'\n';
        for(int h=22;h<=26;h++)for(int A=75;A<90;A++)if(f.results[h][A]){
            int slot=h*90+A;
            auto [i,j,k]=f.marked[slot];
            if(f.results[h][A]%2)throw std::runtime_error("unpaired repair");
            rows<<"W "<<index<<' '<<h<<' '<<A<<' '<<f.results[h][A]/2<<' '<<i<<' '<<j<<' '<<k;
            for(auto r:f.example[slot])rows<<' '<<r;rows<<'\n';
        }
        for(int edge=0;edge<455;edge++)for(int bin=0;bin<15;bin++)if(f.minima[edge][bin])
          rows<<"E "<<index<<' '<<edge<<' '<<bin+75<<' '<<(27-int(f.minima[edge][bin]))<<'\n';
        ++index;
    }
    rows.flush();std::cout.flush();
}
