// Intersect translates of certified plane fragments, using only their incidence flags.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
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
    // A translate with two inside points and one outside point cannot be a line.
    std::unordered_map<int,OffLine> offCache;
    auto offLine=[&](int a,int b) {
        int key=a*N+b;
        auto found=offCache.find(key);
        if(found!=offCache.end()) return found->second;
        Triple shape{0,a,b};
        OffLine out{-1,0};
        for(int r=0;r<3 && out.plane<0;++r){
            int p=shape[r],q=shape[(r+1)%3],z=shape[(r+2)%3];
            for(auto match:pairs[sub(q,p)]){
                int shift=sub(match.anchor,p);
                if(flags[match.plane*N+add(z,shift)]==2){
                    out={match.plane,shift};
                    break;
                }
            }
        }
        offCache.emplace(key,out);
        return out;
    };
    std::unordered_map<int,std::vector<Occurrence>> shapes;
    uint64_t entries=0, checks=0;
    for(int f=0;f<F;++f){
        const auto& pts=inside[f];
        for(int p:pts) for(size_t j=0;j<pts.size();++j) if(pts[j]!=p)
            for(size_t k=j+1;k<pts.size();++k) if(pts[k]!=p){
                int a=sub(pts[j],p), b=sub(pts[k],p);
                if(a>b)std::swap(a,b);
                auto& prior=shapes[a*N+b];
                for(auto other:prior){
                    int g=other.plane, shift=sub(other.anchor,p);
                    if(f==g && shift==0) continue;
                    ++checks;
                    // Current plane translated by shift is compared in the previous plane's frame.
                    int conflictF=-1, conflictG=-1;
                    for(int x:pts) if(flags[g*N+add(x,shift)]==2){conflictF=x;break;}
                    if(conflictF<0) for(int y:inside[g]) if(flags[f*N+sub(y,shift)]==2){conflictG=y;break;}
                    if(conflictF<0 && conflictG<0) continue;
                    std::vector<int> common;
                    for(int x:pts) if(flags[g*N+add(x,shift)]==1) common.push_back(x);
                    if(common.size()<3) throw std::logic_error("shape matching");
                    OffLine nl{-1,0};
                    if(common.size()<4){
                        nl=offLine(a,b);
                        if(nl.plane<0) continue;
                    }
                    std::cout<<"{\"source\":"<<f<<",\"target\":"<<g<<",\"shift\":"<<shift
                      <<",\"source_common\":[";
                    for(size_t i=0;i<common.size();++i)std::cout<<(i?",":"")<<common[i];
                    std::cout<<"],\"source_positive_target_exterior\":"<<conflictF
                      <<",\"target_positive_source_exterior\":"<<conflictG
                      <<",\"nonlinearity_fragment\":"<<nl.plane
                      <<",\"source_to_nonlinearity_shift\":"<<(nl.plane<0?-1:sub(nl.shift,p))
                      <<",\"matches_examined\":"<<checks<<"}\n";
                    return 0;
                }
                prior.push_back({f,p});
                ++entries;
            }
    }
    std::cout<<"{\"unresolved\":true,\"triple_occurrences\":"<<entries
             <<",\"matches_examined\":"<<checks<<"}\n";
}
