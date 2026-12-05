#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word=std::uint64_t;
constexpr int max_length=16, max_term=3000, limbs=3*max_term/64+3;
struct State {
    std::array<Word,limbs> sums{};
    std::array<int,max_length*(max_length+1)/2> pairs{};
    std::array<int,max_length> terms{};
    int size=0,np=0;
    bool mark(int v) const {return (sums[v/64]>>(v%64))&1;}
    void put(int v) {sums[v/64]|=Word(1)<<(v%64);}
    void insert(int x) {
        for(int j=0;j<np;++j)put(x+pairs[j]);
        for(int j=0;j<size;++j)put(2*x+terms[j]);
        put(3*x);
        for(int j=0;j<size;++j)pairs[np++]=x+terms[j];
        pairs[np++]=2*x;
        terms[size++]=x;
    }
};
struct Enumeration {
    int n,p,q,index,anchor;
    std::vector<int> fixed_prefix;
    std::array<State,max_length+1> level;
    std::array<int,max_length+1> row{},cap{};
    std::array<std::uint64_t,max_length+1> counts{};
    int printed=0;
    void visit(int i) {
        ++counts[i-1];
        if(n==16 && i==16) {
            std::cout<<"row15";
            for(int j=1;j<=15;++j)std::cout<<' '<<row[j];
            std::cout<<'\n';
        }
        if(i>n) {
            if (printed++<3) {
                std::cout<<"row";
                for (int j=1;j<=n;++j) std::cout<<' '<<row[j];
                std::cout<<'\n';
            }
            return;
        }
        if(i==index) {
            if(i<=int(fixed_prefix.size())&&fixed_prefix[i-1]!=anchor)return;
            row[i]=anchor;level[i]=level[i-1];visit(i+1);return;
        }
        int lo=row[i-1]+1,hi=cap[i];
        if(i<index)hi=std::min(hi,anchor-(index-i));
        if(i<=int(fixed_prefix.size())){
            lo=std::max(lo,fixed_prefix[i-1]);hi=std::min(hi,fixed_prefix[i-1]);
        }
        if(lo>hi)return;
        auto &s=level[i-1];
        int mx=*std::max_element(s.terms.begin(),s.terms.begin()+s.size);
        std::array<Word,limbs> blocked{};
        for(int j=0;j<s.np;++j) {
            int t=s.pairs[j],b=t%64;
            for(int w=lo/64;w<=std::min(hi/64,(3*mx-t)/64);++w) {
                int u=w+t/64;Word mask=s.sums[u]>>b;
                if(b)mask|=s.sums[u+1]<<(64-b);
                blocked[w]|=mask;
            }
        }
        for(int w=lo/64;w<=hi/64;++w){
            Word choices=~blocked[w];
            if(w==lo/64)choices&=~Word(0)<<(lo%64);
            if(w==hi/64&&hi%64!=63)choices&=(Word(1)<<(hi%64+1))-1;
            while(choices){
                int x=64*w+__builtin_ctzll(choices);choices&=choices-1;
                if(s.mark(3*x))continue;
                bool ok=true;
                for(int j=0;j<s.size;++j)if(s.mark(2*x+s.terms[j])){ok=false;break;}
                if(!ok)continue;
                row[i]=x;level[i]=s;level[i].insert(x);
                visit(i+1);
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc<5)return 2;
    Enumeration x{};
    x.n=std::stoi(argv[1]); x.p=std::stoi(argv[2]);x.q=std::stoi(argv[3]);x.index=std::stoi(argv[4]);
    if(x.n<2||x.n>16||x.p<1||x.q<1||x.index<2||x.index>x.n)return 2;
    for(int i=1;i<=x.n;++i) {
        auto prod=std::int64_t(x.p)*i*i*i;
        auto cap=(prod-(i<x.index))/x.q;
        if(cap>max_term)return 2;
        x.cap[i]=static_cast<int>(cap);
        if(i==x.index) {
            if(prod%x.q||x.cap[i]<=0)return 2;
            x.anchor=x.cap[i];
        }
    }
    for(int j=5;j<argc;++j)x.fixed_prefix.push_back(std::stoi(argv[j]));
    if(!x.fixed_prefix.empty()&&x.fixed_prefix[0]!=0)return 2;
    x.row[1]=0;x.level[1].insert(0);x.level[1].insert(x.anchor);x.visit(2);
    std::cout<<"levels";
    for(int i=1;i<=x.n;++i)std::cout<<' '<<x.counts[i];
    std::cout<<'\n';
}
