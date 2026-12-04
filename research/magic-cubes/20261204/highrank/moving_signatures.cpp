// Group exact p-adic unit characters in two stages; stage-one collisions are refined.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

template<class T>T read(std::ifstream& f) {
    T value;f.read(reinterpret_cast<char*>(&value),sizeof(value));
    if(!f) std::abort(); return value;
}
struct Level {
    int p;
    std::vector<int> lo,mid,hi;
    std::vector<std::uint8_t> cube;
    int tag(int i,int j)const {
        int d=lo[j]-lo[i];
        if(!d) {
            d=mid[j]-mid[i];
            if(!d) d=hi[j]-hi[i];
        }
        return cube[p+d];
    }
};
int main(int argc,char**argv) {
    if(argc!=2)return 2;
    std::ifstream in(argv[1],std::ios::binary);
    int n=read<std::int32_t>(in),nlevels=read<std::int32_t>(in);
    if(n<=0 || nlevels<12 || nlevels>32) return 2;
    std::vector<Level> levels(nlevels);
    for(auto&l:levels) {
        l.p=read<std::int32_t>(in);
        int g=read<std::int32_t>(in),p=l.p;
        l.lo.resize(n);l.mid.resize(n);l.hi.resize(n);
        l.cube.assign(2*p,0);
        int z=1;
        for(int k=0;k<p-1;++k){
            l.cube[z]=l.cube[p+z]=k%3;
            z=int((std::int64_t(z)*g)%p);
        }
        for(int i=0;i<n;++i) {
            std::int64_t v=read<std::int64_t>(in);
            l.lo[i]=v%p;v/=p;l.mid[i]=v%p;l.hi[i]=v/p;
        }
    }
    const int early=11;
    int buckets=1;for(int z=0;z<early;++z)buckets*=3;
    std::vector<int> head(buckets,-1),next(n),key(n),used;
    std::uint64_t pairs=0;
    struct Entry { std::int64_t key; int index; };
    std::vector<Entry> entries;
    for(int i=0;i<n;++i) {
        std::fill(key.begin(),key.end(),0);
        used.clear();
        for(int p=0;p<early;++p) {
            auto& l=levels[p];
            for(int j=0;j<n;++j)key[j]=key[j]*3+l.tag(i,j);
        }
        for(int j=0;j<n;++j)if(j!=i) {
            int k=key[j]; if(head[k]<0) used.push_back(k);
            next[j]=head[k];head[k]=j;
        }
        for(int k:used) {
            int a=head[k];head[k]=-1;
            if(next[a]<0) continue;
            entries.clear();
            for(int j=a;j>=0;j=next[j]) {
                std::int64_t key2=0;
                for(int p=early;p<nlevels;++p)key2=3*key2+levels[p].tag(i,j);
                entries.push_back({key2,j});
            }
            for(unsigned j=0;j<entries.size();++j)for(unsigned t=0;t<j;++t) {
                if(entries[j].key!=entries[t].key)continue;
                ++pairs;
                std::cout<<i<<" "<<entries[t].index<<" "<<entries[j].index<<"\n";
            }
        }
    }
    std::cerr<<"anchors "<<n<<" ordered differences "<<std::uint64_t(n)*(n-1)
             <<" signature pair collisions "<<pairs<<"\n";
}
