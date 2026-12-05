// Intersect translates of certified plane fragments, using only their incidence flags.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <vector>

constexpr int N = 2187;
constexpr int F = 3481;
using Point = uint16_t;
using Triple = std::array<int, 3>;
struct Occurrence { int plane, anchor; };
struct OffLine { int plane, shift; };

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: find-translate-conflict flags.bin");
    std::vector<uint8_t> flags(F*N);
    std::ifstream in(argv[1], std::ios::binary);
    in.read(reinterpret_cast<char*>(flags.data()), flags.size());
    if (!in || in.peek()!=EOF) throw std::runtime_error("bad physical flags");
    std::vector<Point> sums(N*N), neg(N);
    for (int a=0;a<N;++a) for (int b=0;b<N;++b)
        sums[a*N+b]=(a+b)%3+3*sums[(a/3)*N+b/3];
    auto add=[&](int a,int b){return int(sums[a*N+b]);};
    for(int a=0;a<N;++a) neg[a]=add(a,a);
    auto sub=[&](int a,int b){return add(a,neg[b]);};
    std::vector<std::vector<int>> inside(F);
    std::vector<std::vector<Occurrence>> pairs(N);
    for(int f=0;f<F;++f){
        for(int p=0;p<N;++p) if(flags[f*N+p]==1) inside[f].push_back(p);
        for(int p:inside[f]) for(int q:inside[f]) if(p!=q)
            pairs[sub(q,p)].push_back({f,p});
    }
    struct Forced {
        int source,target,shift,insideSource,insideTarget;
        std::vector<int> common;
    };
    std::map<std::pair<int,int>,Forced> forced;
    std::unordered_set<uint64_t> considered;
    std::unordered_map<int,std::vector<Occurrence>> triples;
    uint64_t conflicts=0;
    for(int f=0;f<F;++f){
        const auto& pts=inside[f];
        for(int p:pts)for(size_t j=0;j<pts.size();++j)if(pts[j]!=p)
            for(size_t k=j+1;k<pts.size();++k)if(pts[k]!=p){
                int a=sub(pts[j],p), b=sub(pts[k],p);
                if(a>b)std::swap(a,b);
                auto& prior=triples[a*N+b];
                for(auto o:prior){
                    int g=o.plane,s=sub(o.anchor,p);
                    if(f==g && s==0)continue;
                    if(!considered.insert((uint64_t(f)*F+g)*N+s).second)continue;
                    int x=-1,y=-1;
                    for(int z:pts)if(flags[g*N+add(z,s)]==2){x=z;break;}
                    if(x<0)for(int z:inside[g])if(flags[f*N+sub(z,s)]==2){y=z;break;}
                    if(x<0 && y<0)continue;
                    ++conflicts;
                    std::vector<int> common;
                    for(int z:pts)if(flags[g*N+add(z,s)]==1)common.push_back(z);
                    if(common.size()!=3)throw std::runtime_error("incompatible planes with four shared points");
                    int t=add(add(common[0],common[1]),common[2]),d=N;
                    for(int m=0;m<3;++m){
                        int v=sub(common[m],common[(m+1)%3]);
                        d=std::min({d,v,int(neg[v])});
                    }
                    forced.try_emplace({d,t},Forced{f,g,s,x,y,common});
                }
                prior.push_back({f,p});
            }
    }
    std::cout<<"{\"alignments\":"<<considered.size()<<",\"distinguished_planes\":"<<conflicts<<",\"lines\":[";
    bool first=true;
    for(const auto& [key,w]:forced){
        if(!first) std::cout<<",";
        first=false;
        std::cout<<"{\"d\":"<<key.first<<",\"t\":"<<key.second<<",\"source\":"<<w.source
            <<",\"target\":"<<w.target<<",\"shift\":"<<w.shift<<",\"source_common\":["
            <<w.common[0]<<","<<w.common[1]<<","<<w.common[2]<<"],\"source_positive_target_exterior\":"
            <<w.insideSource<<",\"target_positive_source_exterior\":"<<w.insideTarget<<"}";
    }
    std::cout<<"]}\n";
}
