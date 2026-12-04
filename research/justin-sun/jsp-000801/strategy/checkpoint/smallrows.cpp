#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z=long long;using Row=array<int,5>;using Base=array<Z,5>;using Mask=uint64_t;
struct Graph{
    vector<int>chosen,best;
    vector<Z>x;
    array<Mask,64>edges{};
    bool build(Base d){
        for(auto&z:d)z=abs(z);sort(d.begin(),d.end());
        vector<Z>sums{0};for(auto z:d){auto old=sums;for(auto u:old)sums.push_back(z+u);}
        sort(sums.begin(),sums.end());if(adjacent_find(sums.begin(),sums.end())!=sums.end())return false;
        for(int id=1;id<243;id++){int t=id,nz=0;Z y=0;
            for(auto b:d){int z=t%3;t/=3;if(z==2)z=-1;if(z){nz++;y+=z*b;}}
            if(nz%2 && y>0 && !binary_search(d.begin(),d.end(),y))x.push_back(y);
        }
        sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());
        int n=x.size();for(int i=0;i<n;i++)edges[i]=((Mask(1)<<n)-1)^(Mask(1)<<i);
        for(int i=0;i<5;i++){
            vector<Z>span{0};
            for(int j=0;j<5;j++)if(j!=i){auto a=span;for(auto u:a){span.push_back(u+d[j]);span.push_back(u-d[j]);}}
            sort(span.begin(),span.end());
            auto has=[&](Z a){return binary_search(span.begin(),span.end(),a);};
            for(int u=0;u<n;u++)if(!has(x[u]))
            for(int v=0;v<u;v++)if(!has(x[v])&&!has(x[u]-x[v])&&!has(x[u]+x[v])){
                edges[u]&=~(Mask(1)<<v);edges[v]&=~(Mask(1)<<u);
            }
        }
        return true;
    }
    int color(Mask a){int k=0;while(a){++k;Mask z=a;while(z){int i=countr_zero(z);Mask b=Mask(1)<<i;a^=b;z&=~b&~edges[i];}}return k;}
    void search(Mask a){
        if(chosen.size()>best.size())best=chosen;
        while(a && chosen.size()+color(a)>best.size()){
            int i=countr_zero(a);a&=a-1;chosen.push_back(i);
            search(a&edges[i]);chosen.pop_back();
        }
    }
};
int main(){
    int count=0,top=0;
    for(int a=0;a<=3;a++)for(int b=a;b<=3;b++)for(int c=b;c<=3;c++)for(int d=c;d<=3;d++)for(int e=d;e<=3;e++){
        Row r{a,b,c,d,e};
        if(gcd(gcd(a,b),gcd(c,gcd(d,e)))!=1||(a+b+c+d+e)%2 || e<2)continue;
        // Evaluate a generic point of r.x=0. A row with coordinates <=3 vanishes
        // if and only if its eliminated coefficients (bounded by 18) all vanish.
        Base base{};Z acc=0,p=1;
        for(int i=0;i<4;i++){base[i]=e*p;acc+=r[i]*p;p*=23;}
        base[4]=-acc;
        Graph g;if(!g.build(base))continue;
        g.search((Mask(1)<<g.x.size())-1);
        ++count;top=max(top,int(g.best.size()));
        for(int u:r)cout<<u;cout<<" exterior_max="<<g.best.size()<<"\n";
    }
    cout<<"primitive_orbits="<<count<<" maximum_exterior_clique="<<top<<"\n";
    return 0;
}
