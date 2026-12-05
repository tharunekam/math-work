// Boolean propagation for the independent projection census: every block
// contains zero, one or three chosen vertices; uncovered pairs are forbidden.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using Mask=unsigned __int128;
constexpr Mask universe=(Mask(1)<<66)-1;
int size(Mask v){return std::popcount((std::uint64_t)v)+std::popcount((std::uint64_t)(v>>64));}
int lowest(Mask v){auto a=(std::uint64_t)v;return a?std::countr_zero(a):64+std::countr_zero((std::uint64_t)(v>>64));}
struct Search{
    std::vector<Mask> rows;
    std::array<Mask,66> conflicts{};
    std::set<Mask> solutions;
    unsigned long long nodes=0;
    void visit(Mask yes,Mask no){
        ++nodes;
        Mask seen=0;
        while(true){
            Mask beforeYes=yes,beforeNo=no;
            for(Mask m=yes&~seen;m;m&=m-1)no|=conflicts[lowest(m)];
            seen=yes;
            if((yes&no)||size(yes)>13||66-size(no)<13)return;
            Mask unknown=universe&~(yes|no);
            if(size(yes)==13)no|=unknown;
            if(size(universe&~no)==13)yes|=unknown;
            for(Mask r:rows){
                int a=size(r&yes);
                Mask rest=r&~(yes|no);
                int b=size(rest);
                unsigned possible=0;
                for(int t:{0,1,3})if(a<=t&&t<=a+b)possible|=1u<<t;
                if(!possible)return;
                if(possible==(1u<<a))no|=rest;
                if(possible==(1u<<(a+b)))yes|=rest;
            }
            if(yes==beforeYes&&no==beforeNo)break;
        }
        Mask unknown=universe&~(yes|no);
        if(!unknown){assert(size(yes)==13);solutions.insert(yes);return;}
        std::array<int,66> score{};
        for(Mask r:rows){
            int a=size(r&yes);Mask free=r&unknown;
            if(!a||!free)continue;
            int weight=a==2?96/size(free):1;
            for(Mask m=free;m;m&=m-1)score[lowest(m)]+=weight;
        }
        int chosen=lowest(unknown),best=-1;
        for(Mask m=unknown;m;m&=m-1){
            int i=lowest(m);int s=score[i]+size(conflicts[i]&unknown)/5;
            if(s>best){best=s;chosen=i;}
        }
        Mask q=Mask(1)<<chosen;visit(yes,no|q);visit(yes|q,no);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream input(argv[1]);Search s;
    for(int i=0;i<66;++i)s.conflicts[i]=universe^(Mask(1)<<i);
    for(int a;input>>a;){
        Mask row=0;
        for(int j=0;j<6;++j){
            int x=a;if(j&&!(input>>x))return 3;
            assert(x>=1&&x<=66);row|=Mask(1)<<(x-1);
        }
        assert(size(row)==6);
        for(Mask m=row;m;m&=m-1)s.conflicts[lowest(m)]&=~row;
        s.rows.push_back(row);
    }
    s.visit(0,0);
    std::cout<<"{\"nodes\":"<<s.nodes<<",\"projections\":[";
    bool first=true;
    for(Mask m:s.solutions){
        if(!first)std::cout<<',';
        first=false;std::cout<<'[';
        bool start=true;
        while(m){int i=lowest(m);std::cout<<(start?"":",")<<i+1;start=false;m&=m-1;}
        std::cout<<']';
    }
    std::cout<<"]}\n";
}
