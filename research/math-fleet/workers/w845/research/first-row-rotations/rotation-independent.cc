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
    void accept(const std::vector<int>&order,int slot,int first,int last,int changes,Raw raw,
                std::vector<std::pair<Raw,Raw>>& pairs){
        if(slot==prefix){
            if(changes+(last!=first)>2*arcs||!admissible19[raw&((1u<<19)-1)])return;
            auto [it,inserted]=cache.try_emplace(raw);
            if(inserted){Coefs a{};for(int j=1;j<=prefix;j++)a[j]=(raw>>(j-1)&1U)?-1:1;
                auto t=targetIndex.find(signature(a,prefix));if(t!=targetIndex.end())it->second=t->second;}
            for(auto goal:it->second)pairs.emplace_back(raw,goal);
            return;
        }
        for(int v=0;v<2;v++){
            int next=changes+(v!=last);if(next>2*arcs)continue;
            accept(order,slot+1,first,v,next,raw|(Raw(v)<<(order[slot]-1)),pairs);
        }
    }
    void walk(int n,int switches){
        nodes++;
        int h=0,t=0;for(int j=1;j<n;j++){h-=freeSign[j]*host[n-j];t-=output[j]*target[n-j];}
        for(int c:{-1,1}){
            int l=freeSign[left[n]],r=freeSign[right[n]],s=switches+(l!=c)+(c!=r)-(l!=r);
            if(s>2*arcs)continue;
            freeSign[n]=c;host[n]=mod(h+n*c);
            for(int y=-parity[n];y<=parity[n];y+=2){
                output[n]=y;target[n]=mod(t+n*y);
                if(std::gcd(n,210)==1&&target[n]!=host[n])continue;
                if(n>best){best=n;attaining.clear();for(int j=1;j<=n;j++)attaining+=freeSign[j]>0?'+':'-';}
                if(n<horizon)walk(n+1,s);
            }
        }
    }
    void cell(int a,int b){
        // a/b + 1/(4 H^3) is strictly to the right of a/b and before the next slope breakpoint.
        long long e=4LL*horizon*horizon*horizon;
        long long den=e*b,num=e*a+b;
        std::vector<int> order(prefix);std::iota(order.begin(),order.end(),1);
        auto sample=[&](int n){return n*num%den;};
        std::sort(order.begin(),order.end(),[&](int i,int j){return sample(i)<sample(j);});
        auto [catalogue,fresh]=leading.try_emplace(order);
        if(fresh)for(int bit=0;bit<2;bit++)
            accept(order,1,bit,bit,0,Raw(bit)<<(order[0]-1),catalogue->second);
        for(int n=prefix+1;n<=horizon;n++){
            long long low=-1,high=den+1,small=den+1,large=-1;int smallest=0,largest=0;
            for(int i=1;i<n;i++){
                auto x=sample(i);
                if(x<small){small=x;smallest=i;}if(x>large){large=x;largest=i;}
                if(x<sample(n)&&x>low){low=x;left[n]=i;}if(x>sample(n)&&x<high){high=x;right[n]=i;}
            }
            if(low<0)left[n]=largest;if(high>den)right[n]=smallest;
        }
        for(auto [raw,goal]:catalogue->second){
            int cuts=0;for(int j=0;j<prefix;j++)cuts+=((raw>>(order[j]-1))^(raw>>(order[(j+1)%prefix]-1)))&1;
            for(int j=1;j<=prefix;j++){
                freeSign[j]=(raw>>(j-1)&1U)?-1:1;output[j]=parity[j]*((goal>>(j-1)&1U)?-1:1);
                int a=j*freeSign[j],b=j*output[j];for(int k=1;k<j;k++){a-=freeSign[k]*host[j-k];b-=output[k]*target[j-k];}
                host[j]=mod(a);target[j]=mod(b);
            }
            best=std::max(best,prefix);walk(prefix+1,cuts);
        }
        ++cells;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;int n=std::stoi(argv[1]),k=std::stoi(argv[2]);
    if(n<=prefix||n>maxN||k<1||k>2)return 2;Verifier v(n,k);
    // A tie occurs when the slope denominator divides a difference <= H-1.
    for(int b=1;b<n;b++)for(int a=0;a<b;a++)if(std::gcd(a,b)==1)v.cell(a,b);
    std::cout<<"horizon "<<n<<" arcs "<<k<<" cells "<<v.cells<<" nodes "<<v.nodes<<" last "<<v.best<<"\n"<<v.attaining<<"\n";
}
