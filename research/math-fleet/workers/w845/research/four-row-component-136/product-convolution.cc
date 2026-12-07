#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#ifndef W845_H
#define W845_H 137
#endif
constexpr int H=W845_H;
using A=std::array<int,H+1>;
struct Solver{
    std::array<A,10> partial{};
    std::array<A,9> raw{};
    std::array<int,10> weight{};
    std::vector<std::string> donor;
    std::array<std::vector<int>,H+1> divs;
    std::array<std::array<std::vector<int>,11>,11> masks;
    std::array<bool,401> outputs{};
    int K=0,first=0,release=1,seed=0;
    int budget=-1,minDefect=1;
    bool stop=true;
    A signedDonor{};
    std::ostream* catalogue=nullptr;
    std::uint64_t nodes=0,leaves=0,cap=0;
    bool hit=false;
    void visit(int n,int used=0){
        if(++nodes>cap||hit)return;
        std::array<int,10> base{};
        base[0]=partial[0][n];
        for(int j=0;j<K;j++){
            int w=weight[j],t=base[j];
            for(int d=w;d<n;d+=w)t+=raw[j][d]*partial[j][n-d];
            base[j+1]=t;
        }
        const auto& ds=divs[n];int B=ds.size(),goal=base[K],dc=0;
        for(int k=0;k<B;k++){int j=ds[k],w=weight[j];dc|=int(donor[w-1][n/w-1]=='+')<<k;}
        for(int cnt=0;cnt<=B;cnt++){
            int g=goal+2*cnt-B;
            int loss=std::abs(g)/2;
            if(n<H && (n<release?g!=signedDonor[n]:(budget<0&&loss)))continue;
            if(budget>=0 && (used+loss>budget || (n<minDefect&&loss)))continue;
            const auto& list=masks[B][cnt];auto len=list.size();
            std::uint32_t shift=std::uint32_t(n*1442695041u+seed*175971u);
            for(size_t i=0;i<len;i++){
                int mask=list[(i+(seed?shift:0))%len];
                if((first<0&&n<=-first&&mask!=dc)||(first>0&&((n<first&&mask!=dc)||(n==first&&mask==dc))))continue;
                for(int k=0;k<B;k++)raw[ds[k]][n]=(mask>>k&1)?1:-1;
                int v=0;for(int j=0;j<K;j++){
                    v+=raw[j][n];partial[j+1][n]=base[j+1]+v;
                }
                if(n<H)visit(n+1,used+loss);
                else{
                    leaves++;if(std::abs(g)<=200)outputs[200+g]=true;
                    if(catalogue){
                        auto res=donor;
                        for(int j=0;j<K;j++){int w=weight[j];res[w-1].clear();for(int d=w;d<=H;d+=w)res[w-1]+=(raw[j][d]==1?'+':'-');}
                        *catalogue<<g;for(const auto& s:res)*catalogue<<" "<<s;*catalogue<<"\n";
                    }
                    if(stop&&used+loss==0){
                        hit=true;auto res=donor;
                        for(int j=0;j<K;j++){int w=weight[j];res[w-1].clear();for(int d=w;d<=H;d+=w)res[w-1]+=(raw[j][d]==1?'+':'-');}
                        std::cout<<"HIT "<<g<<"\n";for(const auto& s:res)std::cout<<s<<"\n";std::cout.flush();
                    }
                }
                if(nodes>cap||hit)return;
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc<6)return 2;
    std::ifstream in(argv[1]);std::vector<std::string>rw;std::string a;
    while(in>>a)rw.push_back(a);
    if(rw.size()!=9)return 2;
    auto multiply=[&](int mask){A z{};z[0]=1;for(int j=0;j<9;j++)if(mask>>j&1){
       auto old=z;int w=j+1;for(int n=w;n<=H;n+=w){int s=rw[j][n/w-1]=='+'?1:-1;for(int m=n;m<=H;m++)z[m]+=s*old[m-n];}}return z;};
    for(int j=0;j<9;j++){if(rw[j].size()>H/(j+1))rw[j].resize(H/(j+1));if(rw[j].size()==H/(j+1)-1u)rw[j]+="+";if(rw[j].size()!=H/(j+1))return 2;}
    auto P=multiply(511);
    if(argc<=10)for(int n=0;n<H;n++)if(std::abs(P[n])>1)return 3;
    std::ofstream catalogue;if(argc>9)catalogue.open(argv[9]);
    for(int mask=std::stoi(argv[4]);mask<=std::stoi(argv[5]);mask++)if(__builtin_popcount(unsigned(mask))==std::stoi(argv[2])){
        Solver s;s.donor=rw;s.signedDonor=P;s.cap=std::stoull(argv[3]);s.partial[0]=multiply(mask^511);
        if(argc>9)s.catalogue=&catalogue;
        if(argc>10)s.budget=std::stoi(argv[10]);if(argc>11)s.minDefect=std::stoi(argv[11]);
        if(argc>12)s.stop=bool(std::stoi(argv[12]));
        if(argc>6)s.release=std::stoi(argv[6]);if(argc>7)s.first=std::stoi(argv[7]);if(argc>8)s.seed=std::stoi(argv[8]);
        for(int j=0;j<9;j++)if(mask>>j&1){int k=s.K++,w=j+1;s.weight[k]=w;s.raw[k][0]=1;s.partial[k+1][0]=1;for(int n=w;n<=H;n+=w)s.divs[n].push_back(k);}
        for(int k=0;k<=s.K;k++)for(int m=0;m<(1<<k);m++)s.masks[k][__builtin_popcount(unsigned(m))].push_back(m);
        s.visit(1);std::cout<<mask<<" "<<s.nodes<<" "<<s.leaves<<" "<<(s.nodes<=s.cap?"closed":"limit")<<" ";
        for(int g=-200;g<=200;g++)if(s.outputs[g+200])std::cout<<g<<",";std::cout<<"\n"<<std::flush;
        if(s.hit)return 0;
    }
}
