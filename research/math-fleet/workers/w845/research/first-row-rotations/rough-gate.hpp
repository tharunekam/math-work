#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using U=std::uint64_t;
constexpr int N=137,low=19,mid=31,gate=43;
using Coef=std::array<int,N+1>;
using Log=std::array<U,N+1>;
struct Gate {
    Coef parity{},rough{};std::array<std::unordered_set<U>,3> hashes;
    std::vector<unsigned char> allowed;
    std::unordered_map<std::uint32_t,bool> midCache;
    static U combine(U h,U x){
        x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;x^=x>>31;
        return (h^x)*0x9e3779b97f4a7c15ULL;
    }
    void targets(int n,Coef&a,Log&v,U h){
        U old=0;for(int j=1;j<n;j++)old-=U(a[j])*v[n-j];
        for(int s=-parity[n];s<=parity[n];s+=2){a[n]=s;v[n]=old+U(n)*U(s);
            U next=rough[n]?combine(h,v[n]):h;
            if(n==low||n==mid||n==gate)hashes[n==low?0:n==mid?1:2].insert(next);
            if(n<gate)targets(n+1,a,v,next);
        }
    }
    U word_hash(U word,int end)const{
        Log v{};Coef a{};U h=0;
        for(int n=1;n<=end;n++){
            a[n]=(word>>(n-1)&1)?-1:1;
            U x=U(n)*U(a[n]);for(int j=1;j<n;j++)x-=U(a[j])*v[n-j];v[n]=x;
            if(rough[n])h=combine(h,x);
        }return h;
    }
    Gate():allowed(1u<<low){
        parity[0]=1;for(int w=1;w<=9;w++)for(int n=w;n<=N;n++)parity[n]^=parity[n-w];
        for(int n=1;n<=N;n++)rough[n]=std::gcd(n,210)==1;
        Coef a{};Log v{};targets(1,a,v,0);
        for(unsigned w=0;w<allowed.size();w++)allowed[w]=hashes[0].count(word_hash(w,low))!=0;
    }
    bool pass(U w){
        if(!allowed[w&((1u<<low)-1)])return false;
        auto p=std::uint32_t(w&0x7fffffffU);auto it=midCache.find(p);
        if(it==midCache.end())it=midCache.emplace(p,bool(hashes[1].count(word_hash(p,mid)))).first;
        if(!it->second)return false;
        return hashes[2].count(word_hash(w,gate));
    }
};
