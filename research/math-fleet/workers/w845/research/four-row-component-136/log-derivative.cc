#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using U = std::uint64_t;
#ifndef W845_H
#define W845_H 137
#endif
constexpr int H=W845_H;
struct Row {
    int w;
    std::array<int,H+1> f{};
    std::array<U,H+1> e{};
    explicit Row(int weight) : w(weight) { f[0]=1; }
    U old(int n) const {
        U z=0;
        for(int i=w;i<n;i+=w) z-=e[i]*U(f[n-i]);
        return z;
    }
    void set(int n,int s,U v) { f[n]=s; e[n]=v+U(n)*U(s); }
};
struct Search {
    std::vector<Row> rows;
    std::vector<std::string> donor;
    std::array<U,H+1> target{};
    std::array<std::vector<int>,H+1> idx;
    U nodes=0,leaves=0,cap;
    int original;
    int release=H+1;
    int firstChange=0;
    unsigned orderSeed=0;
    std::ostream* saveFlat=nullptr;
    Row output{1};
    std::array<int,H+1> donorProduct{};
    bool hit=false;
    std::array<bool,401> seen{};
    void visit(int n) {
        if(++nodes>cap || hit)return;
        const auto &slots=idx[n];
        std::array<U,10> base{};
        U old=0;
        for(size_t i=0;i<slots.size();i++) old+=(base[i]=rows[slots[i]].old(n));
        int o=0;bool targetOn=release<=H, moveOutput=targetOn&&n>=release&&n<H&&donorProduct[n]!=0;
        U oe=0;
        if(targetOn){oe=output.old(n);old-=oe;o=(n<release?donorProduct[n]:0);}
        unsigned lim=(1u<<(slots.size()+moveOutput));
        unsigned donorMask=0;
        for(size_t k=0;k<slots.size();k++){
            int w=rows[slots[k]].w;
            donorMask|=unsigned(donor[w-1][n/w-1]=='+')<<k;
        }
        if(moveOutput)donorMask|=unsigned(donorProduct[n]>0)<<slots.size();
        unsigned perm=orderSeed?((orderSeed+n*0x9e3779b9u)*0x85ebca6bu)>>(32-std::min<unsigned>(1+slots.size(),20)):0;
        for(unsigned imask=0;imask<lim;imask++){
            unsigned mask=(imask^donorMask^(perm&unsigned(lim-1)));
            bool changed=((mask^donorMask)&((1u<<slots.size())-1))!=0;
            if((firstChange<0&&n<=-firstChange&&changed)||
               (firstChange>0&&((n<firstChange&&changed)||(n==firstChange&&!changed))))continue;
            if(moveOutput)o=(mask>>slots.size()&1)?1:-1;
            int sum=2*__builtin_popcount(mask&((1u<<slots.size())-1))-int(slots.size())-o;
            U d=old+U(n)*U(sum)-target[n];
            if(n<H && d)continue;
            for(size_t i=0;i<slots.size();i++)
                rows[slots[i]].set(n,(mask>>i&1)?1:-1,base[i]);
            if(targetOn)output.set(n,o,oe);
            if(n<H)visit(n+1);
            else {
                ++leaves;
                std::int64_t difference=std::int64_t(d);
                if(difference%n)std::abort();
                auto g=(targetOn?o:original)+difference/n;
                if(-200<=g && g<=200)seen[g+200]=true;
                if(std::abs(g)<=1){
                    auto words=donor;
                    for(auto &r:rows){words[r.w-1]="";for(int k=r.w;k<=H;k+=r.w)words[r.w-1]+=(r.f[k]==1?'+':'-');}
                    if(saveFlat){*saveFlat<<g;for(auto&s:words)*saveFlat<<" "<<s;*saveFlat<<"\n";}
                    else {hit=true;std::cout<<"HIT "<<g<<"\n";for(auto&s:words)std::cout<<s<<"\n";std::cout<<std::flush;}
                }
            }
            if(nodes>cap||hit)return;
        }
    }
};
int main(int argc,char **argv){
    if(argc<6)return 2;
    std::ifstream in(argv[1]);std::vector<std::string> donor;std::string word;
    while(in>>word)donor.push_back(word);
    if(donor.size()!=9)return 2;
    std::vector<Row> full;std::array<int,H+1>P{};P[0]=1;
    for(int w=1;w<=9;w++){
        if(int(donor[w-1].size())>H/w)donor[w-1].resize(H/w);
        if(int(donor[w-1].size())==H/w-1)donor[w-1]+="+";
        if(int(donor[w-1].size())!=H/w)return 2;
        Row r(w);auto prev=P;
        for(int n=w;n<=H;n+=w){int s=donor[w-1][n/w-1]=='+'?1:-1;for(int k=n;k<=H;k++)P[k]+=s*prev[k-n];r.set(n,s,r.old(n));}
        full.push_back(r);
    }
    for(int i=0;i<H;i++)if(std::abs(P[i])>1)return 3;
    auto t=std::chrono::steady_clock::now();
    int count=std::stoi(argv[2]),first=std::stoi(argv[4]),last=std::stoi(argv[5]);
    U cap=std::stoull(argv[3]);
    std::ofstream catalogue;if(argc>9)catalogue.open(argv[9]);
    for(int mask=first;mask<=last;mask++)if(__builtin_popcount(unsigned(mask))==count){
        Search s;s.original=P[H];s.donor=donor;s.cap=cap;if(argc>6)s.release=std::stoi(argv[6]);
        if(argc>7)s.firstChange=std::stoi(argv[7]);if(argc>8)s.orderSeed=std::stoul(argv[8]);
        if(argc>9)s.saveFlat=&catalogue;
        s.donorProduct=P;
        for(int j=0;j<9;j++)if(mask>>j&1){int h=s.rows.size();s.rows.emplace_back(j+1);
            for(int n=j+1;n<=H;n+=j+1){s.idx[n].push_back(h);s.target[n]+=full[j].e[n];}}
        if(s.release<=H){Row baseline(1);for(int n=1;n<=H;n++){baseline.set(n,P[n],baseline.old(n));s.target[n]-=baseline.e[n];}}
        s.visit(1);
        std::cout<<mask<<" "<<s.nodes<<" "<<s.leaves<<" "<<(s.nodes<=s.cap?"closed":"limit")<<" ";
        for(int i=-200;i<=200;i++)if(s.seen[i+200])std::cout<<i<<",";
        std::cout<<"\n"<<std::flush;
        if(s.hit)return 0;
    }
    std::cerr<<"seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
}
