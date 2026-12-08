// Rational clique search with independent denominators at the four neighbors of 1.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
using W=unsigned __int128;
using R=pair<int,int>;
bool edge(const R& x,const R& y) {
    W a=U(x.first)*y.second,b=U(y.first)*x.second,z=(a*a+b*b)/2;
    U s=U(sqrt(static_cast<long double>(z)));
    while(W(s)*s>z)--s;
    while(W(s+1)*(s+1)<=z)++s;
    return W(s)*s==z;
}
struct Gate {
    int p;
    vector<int> cls;
    vector<vector<U>> mask;
    Gate(int prime,const vector<R>& v):p(prime),mask(p+1,vector<U>((v.size()+63)/64)) {
        vector<int> inv(p),square(p);
        for(int j=1;j<p;++j)for(int k=1;k<p;++k)if(j*k%p==1){inv[j]=k;break;}
        for(int j=0;j<p;++j)square[j*j%p]=1;
        for(auto [a,b]:v)cls.push_back(b%p?a%p*inv[b%p]%p:p);
        for(int s=0;s<=p;++s)for(size_t i=0;i<v.size();++i) {
            int t=cls[i];
            int n=s==p?(t==p?0:1):(t==p?1:s*s+t*t);
            if(square[(2*n)%p])mask[s][i/64]|=U(1)<<(i%64);
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=2&&argc!=3)return 2;
    int h=stoi(argv[1]);if(h<1||h>20000000)return 2;
    vector<R> v;
    for(int u=2;int64_t(u)*u<=2LL*h;++u)for(int w=1;w<u;++w) {
        if((u-w)%2==0||gcd(u,w)!=1)continue;
        int m=u*u-w*w,n=2*u*w,b=m+n;
        if(b<=h)v.emplace_back(abs(m-n),b);
    }
    sort(v.begin(),v.end());
    if(unique(v.begin(),v.end())!=v.end())throw logic_error("duplicate normalized coordinate");
    vector<Gate> gates;
    for(int p:{5,11,13,19,29,37,43,53,59,61,67,83,101,107,109,131,139,149,157})gates.emplace_back(p,v);
    ofstream triangle_list;
    if(argc==3){triangle_list.open(argv[2]);if(!triangle_list)return 3;}
    vector<vector<int>> adj(v.size());
    U candidates=0,triangles=0,quadruples=0,quintuples=0;
    vector<array<int,3>> quads;
    vector<array<int,4>> quints;
    for(size_t i=0;i<v.size();++i) {
        vector<const U*> rows;
        for(const Gate& g:gates)rows.push_back(g.mask[g.cls[i]].data());
        for(size_t j=i/64;j<(v.size()+63)/64;++j) {
            U bits=j==i/64?((i%64==63)?0:(~U(0)<<(i%64+1))):~U(0);
            for(auto row:rows){bits&=row[j];if(!bits)break;}
            while(bits) {
                int t=int(j*64+__builtin_ctzll(bits));bits&=bits-1;++candidates;
                if(t<int(v.size())&&edge(v[i],v[t])){
                    adj[i].push_back(t);++triangles;
                    if(argc==3)triangle_list<<v[i].first<<" "<<v[i].second<<" "<<v[t].first<<" "<<v[t].second<<"\n";
                }
            }
        }
    }
    if(h<=1500)for(size_t i=0;i<v.size();++i)for(size_t j=i+1;j<v.size();++j)
        if(edge(v[i],v[j])!=binary_search(adj[i].begin(),adj[i].end(),int(j)))throw logic_error("filter lost edge");
    for(size_t i=0;i<v.size();++i)for(int j:adj[i]) {
        vector<int> common;
        set_intersection(adj[i].begin(),adj[i].end(),adj[j].begin(),adj[j].end(),back_inserter(common));
        for(int k:common) {
            ++quadruples;quads.push_back({int(i),j,k});
            for(int l:adj[k])if(binary_search(common.begin(),common.end(),l)){
                ++quintuples;quints.push_back({int(i),j,k,l});
            }
        }
    }
    cout<<"{\"H\":"<<h<<",\"neighbors\":"<<v.size()<<",\"square_tests\":"<<candidates<<",\"triangles\":"<<triangles
        <<",\"quadruples\":"<<quadruples<<",\"quintuples\":"<<quintuples;
    auto examples=[&](const auto& groups) {
        cout<<"[";
        bool rest=false;
        for(const auto& g:groups){if(rest)cout<<",";rest=true;cout<<"[[1,1]";for(int i:g)cout<<",["<<v[i].first<<","<<v[i].second<<"]";cout<<"]";}
        cout<<"]";
    };
    cout<<",\"quadruple_sets\":";examples(quads);cout<<",\"quintuple_sets\":";examples(quints);cout<<"}\n";
}
