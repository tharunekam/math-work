#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using Line=unsigned;
using Model=std::array<std::uint64_t,3>;
using Key=std::uint64_t;
Line bit(int x){return 1u<<x;}
using Trio=std::array<Line,3>;
// Base-three digits describe a line's two labels or absence on each fibre.
// First occupied label fixes the otherwise arbitrary flip in that fibre.
Key key(const Trio &lines,int count){
    std::array<int,6> values{};
    for(int d=0;d<6;++d){
        int first=0,v=0;
        for(int i=0;i<count;++i){
            int symbol=(lines[i]>>(2*d))&3;
            assert(symbol!=3);
            if(symbol && !first)first=symbol;
            v=3*v+(symbol==0?0:symbol==first?1:2);
        }
        values[d]=v;
    }
    std::sort(values.begin(),values.end());
    Key ans=0;for(int v:values)ans=32*ans+v;
    return ans;
}
// Identify a 3+3 partition independently of the order of its two sides.
unsigned cut(Line l){
    unsigned occupied=0;
    for(unsigned d=0;d<6;++d)if(l & (3u<<(2*d)))occupied|=1u<<d;
    assert(std::popcount(occupied)==3);
    return std::min(occupied,63u^occupied);
}
int main(int argc,char **argv){
    if(argc!=2)return 2;
    std::vector<Line> all;
    for(int a=0;a<12;++a)for(int b=a+1;b<12;++b)for(int c=b+1;c<12;++c)
        if(a/2!=b/2&&b/2!=c/2)all.push_back(bit(a)|bit(b)|bit(c));
    assert(all.size()==160);
    std::map<Line,int> id;for(int i=0;i<160;++i)id[all[i]]=i;
    std::ifstream in(argv[1]);std::array<std::array<Line,20>,26> seeds{};
    for(auto &m:seeds)for(auto &l:m){
        int a,b,c;if(!(in>>a>>b>>c))return 3;l=bit(a)|bit(b)|bit(c);assert(id.count(l));
    }
    std::set<Model> distinct;
    std::array<int,6> perm{0,1,2,3,4,5};
    do for(int flips=0;flips<64;++flips){
        std::map<Line,int> remap;
        for(Line l:all){
            Line s=0;
            for(int x=0;x<12;++x)if(l&bit(x))s|=bit(2*perm[x/2]+((x%2)^((flips>>(x/2))&1)));
            remap[l]=id.at(s);
        }
        for(auto &m:seeds){
            Model s{};for(auto l:m){int n=remap.at(l);s[n/64]|=std::uint64_t(1)<<(n%64);}
            distinct.insert(s);
        }
    }while(std::next_permutation(perm.begin(),perm.end()));
    assert(distinct.size()==115200);
    std::set<Key> allowed2,allowed3;
    for(const auto &model:seeds)for(Line a:model)for(Line b:model)if(a!=b){
        allowed2.insert(key({a,b,0},2));
        for(Line c:model)if(a!=c&&b!=c)allowed3.insert(key({a,b,c},3));
    }
    unsigned pairs=0,goodPairs=0,triples=0,goodTriples=0;
    std::map<Key,std::pair<unsigned,Trio>> missing;
    for(unsigned i=0;i<all.size();++i)for(unsigned j=0;j<i;++j){
        Line a=all[i],b=all[j];if(std::popcount(a&b)>1)continue;
        ++pairs; assert(allowed2.count(key({a,b,0},2))==1); ++goodPairs;
        for(unsigned k=0;k<j;++k){
            Line c=all[k];if(std::popcount(a&c)>1||std::popcount(b&c)>1)continue;
            ++triples;
            bool embeds=allowed3.count(key({a,b,c},3));
            bool oneCut=cut(a)==cut(b)&&cut(b)==cut(c);
            assert(embeds==!oneCut);
            if(embeds){++goodTriples;continue;}
            Trio rows{a,b,c};std::sort(rows.begin(),rows.end());Key least=UINT64_MAX;
            do{least=std::min(least,key(rows,3));}while(std::next_permutation(rows.begin(),rows.end()));
            auto &[n,rep]=missing[least];++n;rep=rows;
        }
    }
    std::cout<<"{\"labelled_planes\":"<<distinct.size()<<",\"legal_pairs\":"<<pairs
             <<",\"embedded_pairs\":"<<goodPairs<<",\"legal_triples\":"<<triples
             <<",\"embedded_triples\":"<<goodTriples<<",\"missing_orbits\":[";
    bool first=true;for(auto &[k,v]:missing){
        if(!first)std::cout<<',';
        first=false;
        std::cout<<"{\"count\":"<<v.first<<",\"line_masks\":["<<v.second[0]<<','<<v.second[1]<<','<<v.second[2]<<"]}";
    }
    std::cout<<"],\"cut_criterion_checked\":true}\n";
}
