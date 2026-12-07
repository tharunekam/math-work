#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

constexpr int prefix=31, maxN=100, prime=65521;
using Raw=std::uint32_t;
using Coefs=std::array<int,maxN+1>;
using Key=std::array<int,8>;
constexpr int rough[prefix]={1,11,13,17,19,23,29,31};
int mod(int x){return (x%prime+prime)%prime;}

struct Verifier{
    int horizon,arcs,best=0;std::uint64_t cells=0,nodes=0;
    Coefs parity{},freeSign{},host{},target{},output{},left{},right{};
    std::map<Key,std::vector<Raw>> targetIndex;
    std::unordered_map<Raw,std::vector<Raw>> cache;
    std::map<std::vector<int>,std::vector<std::pair<Raw,Raw>>> leading;
    std::vector<unsigned char> admissible19;
    std::string attaining;
    Verifier(int n,int k):horizon(n),arcs(k),admissible19(1u<<19,0){
        // Invert the unsigned denominator modulo two to find the allowed target sites.
        std::uint64_t D=1;for(int j=1;j<=9;j++)D^=D<<j;
        parity[0]=1;
        for(int j=1;j<=horizon;j++)for(int z=1;z<=45&&z<=j;z++)if(D>>z&1ULL)parity[j]^=parity[j-z];
        std::set<std::array<int,5>> low;
        std::vector<int> positions;for(int j=1;j<=prefix;j++)if(parity[j])positions.push_back(j);
        for(unsigned bits=0;bits<(1u<<positions.size());bits++){
            Coefs a{};Raw mask=0;
            for(unsigned j=0;j<positions.size();j++){
                int at=positions[j];a[at]=(bits>>j&1U)?-1:1;
                if(a[at]<0)mask|=1u<<(at-1);
            }
            Key key=signature(a,prefix);
            targetIndex[key].push_back(mask);
            low.insert({key[0],key[1],key[2],key[3],key[4]});
        }
        for(unsigned w=0;w<admissible19.size();w++){
            Coefs a{};for(int n=1;n<=19;n++)a[n]=(w>>(n-1)&1U)?-1:1;
            Key k=signature(a,19);
            admissible19[w]=low.count({k[0],k[1],k[2],k[3],k[4]});
        }
    }
    Key signature(const Coefs& a,int n){
        // Explicit inverse-times-derivative, with computations reduced modulo 65521.
        Coefs inverse{};inverse[0]=1;
        for(int j=1;j<=n;j++){int z=0;for(int k=1;k<=j;k++)z-=a[k]*inverse[j-k];inverse[j]=mod(z);}
        Key key{};
        for(int t=0;t<8&&rough[t]<=n;t++){long long z=0;int j=rough[t];
            for(int k=1;k<=j;k++)z+=static_cast<long long>(k*a[k])*inverse[j-k];
            key[t]=mod(z%prime);}
        return key;
    }
};

struct MachineCheck{
    Verifier v;
    int transitions[10]{},orderMode;
    std::size_t graphs=0,labels=0,nodes=0;int best=0;
    std::set<std::string> tested;
    std::unordered_map<Raw,std::vector<Raw>> assignments;
    MachineCheck(int n,int mode):v(n,1),orderMode(mode){}
    int state(int n){
        int s=0;
        if(orderMode){while(n){s=transitions[s*2+(n&1)];n>>=1;}return s;}
        int top=1;while(top*2<=n)top*=2;
        while(top>1){top/=2;s=transitions[s*2+((n&top)!=0)];}return s;
    }
    void goals(int n,const Coefs& rawlog){
        nodes++;
        int prior=0;for(int k=1;k<n;k++)prior-=v.output[k]*v.target[n-k];
        for(int val=-v.parity[n];val<=v.parity[n];val+=2){
            v.output[n]=val;v.target[n]=mod(prior+n*val);
            if(std::gcd(n,210)==1 && v.target[n]!=rawlog[n])continue;
            best=std::max(n,best);
            if(n<v.horizon)goals(n+1,rawlog);
        }
    }
    void run(){
        int total=1;for(int k=0;k<10;k++) total*=5;
        for(int table=0;table<total;table++){
            int z=table;for(int k=0;k<10;k++){transitions[k]=z%5;z/=5;}
            // Select the breadth-first representative; require unreachable edges all zero.
            int introduced=1;bool canonical=true;
            for(int k=0;k<10 && canonical;k++){
                if(k>=2*introduced){if(transitions[k])canonical=false;continue;}
                if(transitions[k]>introduced){canonical=false;continue;}
                if(transitions[k]==introduced)++introduced;
            }
            if(!canonical)continue;
            graphs++;
            Raw indicator[5]={};for(int n=1;n<=prefix;n++)indicator[state(n)]|=1U<<(n-1);
            for(int mask=0;mask<(1<<introduced);mask++){
                labels++;Raw w=0;for(int k=0;k<introduced;k++)if(mask>>k&1)w|=indicator[k];
                if(!v.admissible19[w&((1U<<19)-1)])continue;
                auto [slot,fresh]=assignments.try_emplace(w);
                if(fresh){Coefs a{};for(int j=1;j<=prefix;j++)a[j]=(w>>(j-1)&1U)?-1:1;
                    auto it=v.targetIndex.find(v.signature(a,prefix));if(it!=v.targetIndex.end())slot->second=it->second;}
                if(slot->second.empty())continue;
                std::string full;Coefs a{},ghost{};
                for(int j=1;j<=v.horizon;j++){a[j]=(mask>>state(j)&1U)?-1:1;full+=a[j]<0?'-':'+';}
                if(!tested.insert(full).second)continue;
                for(int j=1;j<=v.horizon;j++){int g=j*a[j];for(int k=1;k<j;k++)g-=a[k]*ghost[j-k];ghost[j]=mod(g);}
                for(Raw target:slot->second){
                    for(int j=1;j<=prefix;j++){
                        v.output[j]=v.parity[j]*((target>>(j-1)&1U)?-1:1);
                        int g=j*v.output[j];for(int k=1;k<j;k++)g-=v.output[k]*v.target[j-k];v.target[j]=mod(g);
                    }
                    goals(prefix+1,ghost);
                }
            }
        }
        std::cout<<"tables "<<total<<" graphs "<<graphs<<" labels "<<labels<<" prefixes "<<tested.size()
                 <<" target_visits "<<nodes<<" latest "<<best<<" mode "<<orderMode<<"\n";
    }
};
int main(int argc,char**argv){if(argc!=3)return 2;MachineCheck c(std::stoi(argv[1]),std::stoi(argv[2]));c.run();}
