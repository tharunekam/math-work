#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask=unsigned;
constexpr int N=14;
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
    int index, bound;
    std::ostream& output;
    Search(const std::string& word,int ix,int q,std::ostream& o):index(ix),bound(q),output(o){
        size_t at=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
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
        ++nodes;Rows r{};int sum=0;
        for(int i=0;i<N;i++){r[i]=s.must[i]|opt[i][s.allow[i]];sum+=value(num(r[i]));}
        if(sum<bound)return;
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
        ++count;output<<index;
        for(Mask row:r)output<<'\t'<<row;
        output<<'\n';
        if(!output)throw std::runtime_error("row write failure");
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
    if(argc!=2)return 2;
    int bound=std::stoi(argv[1]),index=0;std::string w;
    std::cerr<<"class\tnodes\torientations\n";
    while(std::getline(std::cin,w)){
        Search f(w,index,bound,std::cout);State s;
        for(int i=0;i<N;i++)s.allow[i]=full^(1u<<i);
        f.visit(s);std::cerr<<index<<'\t'<<f.nodes<<'\t'<<f.count<<'\n'<<std::flush;
        if(!std::cerr)throw std::runtime_error("count write failure");
        ++index;
    }
    std::cout.flush();
    if(!std::cout||std::cin.bad())throw std::runtime_error("stream failure");
}
