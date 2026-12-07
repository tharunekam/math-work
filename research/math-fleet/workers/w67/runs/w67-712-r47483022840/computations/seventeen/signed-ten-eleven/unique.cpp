// Deduplicate labelled ternary relations. Invariants select candidates; equality requires a full permutation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Bits=uint16_t;
using U64=uint64_t;
constexpr int MAX=16;
static int n;
static U64 mix(U64 h,U64 v) { return (h^v)*1099511628211ULL; }
struct Family {
    array<array<Bits,MAX>,MAX> link{};
    array<U64,MAX> colour{};
    U64 key=0;
    explicit Family(const string& w) {
        array<int,MAX> deg{}; int z=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,z++) {
            if(w[z]=='0')continue;
            if(w[z]!='1')abort();
            deg[i]++;deg[j]++;deg[k]++;
            link[i][j]|=1u<<k;link[j][i]|=1u<<k;link[i][k]|=1u<<j;
            link[k][i]|=1u<<j;link[j][k]|=1u<<i;link[k][j]|=1u<<i;
        }
        array<unsigned,MAX> scratch{};
        for(int i=0;i<n;i++){
            int m=0;for(int j=0;j<n;j++)if(i!=j)scratch[m++]=deg[j]*16+__builtin_popcount(link[i][j]);
            sort(scratch.begin(),scratch.begin()+m);
            U64 h=deg[i]+1;for(int j=0;j<m;j++)h=mix(h,scratch[j]);colour[i]=h;
        }
        auto sorted=colour;sort(sorted.begin(),sorted.begin()+n);
        for(int i=0;i<n;i++)key=mix(key,sorted[i]);
    }
};
static bool matches(const Family& a,const Family& b,int placed,Bits used,array<int,MAX>& order,array<int,MAX>& img){
    if(placed==n)return true;
    int next=-1,bestsize=n+1;Bits best=0;
    for(int i=0;i<n;i++)if(img[i]<0){
        Bits possible=0;
        for(int j=0;j<n;j++)if(!(used>>j&1)&&a.colour[i]==b.colour[j]){
            bool ok=true;
            for(int t=0;t<placed&&ok;t++){
                int u=order[t]; Bits src=a.link[i][u],dst=b.link[j][img[u]];
                if(__builtin_popcount(src)!=__builtin_popcount(dst)){ok=false;break;}
                for(int s=0;s<t;s++)if(((src>>order[s])&1)!=((dst>>img[order[s]])&1)){ok=false;break;}
            }
            if(ok)possible|=1u<<j;
        }
        if(!possible)return false;
        int count=__builtin_popcount(possible);
        if(count<bestsize){next=i;bestsize=count;best=possible;}
    }
    order[placed]=next;
    for(;best;best &= best-1){
        int j=__builtin_ctz(best);img[next]=j;
        if(matches(a,b,placed+1,used|(1u<<j),order,img))return true;
    }
    img[next]=-1;
    return false;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;n=atoi(argv[1]);if(n<3||n>16)return 2;
    vector<Family> types;unordered_map<U64,vector<size_t>> buckets;string word;
    uint64_t words=0,comparisons=0;
    while(getline(cin,word)){
        if(word.size()!=static_cast<size_t>(n*(n-1)*(n-2)/6))return 3;
        words++;Family current(word);auto& entries=buckets[current.key];bool found=false;
        for(size_t idx:entries){
            array<int,MAX> order{},img;img.fill(-1);comparisons++;
            if(matches(current,types[idx],0,0,order,img)){found=true;break;}
        }
        if(!found){entries.push_back(types.size());types.push_back(current);cout<<word<<'\n';}
    }
    cerr<<"words="<<words<<" types="<<types.size()<<" comparisons="<<comparisons<<"\n";
}
