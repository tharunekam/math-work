// Intersect translates of certified plane fragments, using only their incidence flags.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <queue>
#include <vector>

constexpr int N = 2187;
constexpr int F = 3481;
using Point = uint16_t;
using Triple = std::array<int, 3>;
struct Occurrence { int plane, anchor; };
struct OffLine { int plane, shift; };

int main(int argc, char** argv) {
    if (argc != 6) throw std::runtime_error("usage: find-signed-translate-conflict flags.bin geometry.bin model.tsv absolute.bin conditional.bin");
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
    std::array<int16_t,N> signedSum;
    std::ifstream geometry(argv[2], std::ios::binary);
    geometry.read(reinterpret_cast<char*>(signedSum.data()), 2*N);
    if(!geometry) throw std::runtime_error("signed geometry");
    std::ifstream model(argv[3]);
    int axis,total;
    while(model>>axis>>total) signedSum[axis]=signedSum[neg[axis]]=total;
    if(!model.eof()) throw std::runtime_error("signed model");
    auto readMask=[](const char* name){
        std::vector<uint8_t> mask((N*N+7)/8);
        std::ifstream stream(name,std::ios::binary);
        stream.read(reinterpret_cast<char*>(mask.data()),mask.size());
        if(!stream || stream.peek()!=EOF)throw std::runtime_error("signed mask");
        return mask;
    };
    auto absolute=readMask(argv[4]), conditional=readMask(argv[5]);
    auto banned=[](const auto& mask,int d,int t){
        int i=d*N+t;
        return (mask[i/8]>>(i%8))&1;
    };
    auto forbidden=[&](int a,int b){
        int t=add(a,b);
        for(int x:{a,b,sub(a,b)}){
            int d=std::min(x,int(neg[x]));
            if(signedSum[d]>=0 && signedSum[d]!=t) return d;
            if(banned(absolute,d,t) || banned(conditional,d,t)) return d;
        }
        return -1;
    };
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
    struct Identity {
        int f,g,shift,aux,auxShift,axis;
        std::vector<int> common;
    };
    std::vector<Identity> edges;
    std::vector<std::vector<std::pair<int,int>>> adjacent(F);
    std::unordered_map<int,std::vector<Occurrence>> shapes;
    std::unordered_set<uint64_t> considered;
    for(int f=0;f<F;++f){
        const auto& pts=inside[f];
        for(int p:pts) for(size_t j=0;j<pts.size();++j) if(pts[j]!=p)
            for(size_t k=j+1;k<pts.size();++k) if(pts[k]!=p){
                int a=sub(pts[j],p), b=sub(pts[k],p);
                if(a>b)std::swap(a,b);
                auto& prior=shapes[a*N+b];
                for(auto other:prior){
                    int g=other.plane, shift=sub(other.anchor,p);
                    if(f==g && shift==0)continue;
                    uint64_t key=(uint64_t(f)*F+g)*N+shift;
                    if(!considered.insert(key).second)continue;
                    std::vector<int> common;
                    for(int x:pts) if(flags[g*N+add(x,shift)]==1){
                        common.push_back(x);
                        if(common.size()==4)break;
                    }
                    if(common.size()<3)throw std::logic_error("bad shape match");
                    OffLine nl{-1,0};
                    int axis=-1;
                    if(common.size()<4){
                        axis=forbidden(a,b);
                        if(axis<0)nl=offLine(a,b);
                        if(axis<0 && nl.plane<0)continue;
                    }
                    int i=edges.size();
                    edges.push_back({f,g,shift,nl.plane,nl.plane<0?-1:sub(nl.shift,p),axis,common});
                    adjacent[f].push_back({i,1});
                    adjacent[g].push_back({i,-1});
                }
                prior.push_back({f,p});
            }
    }

    auto writeEdge=[&](int i,bool reverse){
        const auto& e=edges[i];
        std::cout<<"{\"reverse\":"<<(reverse?"true":"false")<<",\"source\":"<<e.f<<",\"target\":"<<e.g<<",\"shift\":"<<e.shift
          <<",\"nonlinearity_fragment\":"<<e.aux<<",\"source_to_nonlinearity_shift\":"<<e.auxShift
          <<",\"forbidden_line_axis\":"<<e.axis<<",\"source_common\":[";
        for(size_t j=0;j<e.common.size();++j)std::cout<<(j?",":"")<<e.common[j];
        std::cout<<"]}";
    };
    // Starting with all positive assertions, move points along every verified equality.
    // Each discovered assertion keeps its predecessor, permitting an independent replay.
    const int initial=-1,unseen=-2;
    std::vector<int> via(F*N,unseen),parent(F*N,unseen);
    std::queue<int> q;
    std::vector<int> count(F,0);
    for(int f=0;f<F;++f)for(int p:inside[f]){
        int i=f*N+p;
        via[i]=initial;
        q.push(i);
        ++count[f];
    }
    auto writePath=[&](int i){
        std::vector<std::pair<int,bool>> path;
        while(via[i]!=initial){
            if(via[i]<0)throw std::logic_error("unreachable point requested");
            const auto& e=edges[via[i]];
            int from=parent[i];
            bool forward=e.f==from/N && e.g==i/N && add(from%N,e.shift)==i%N;
            path.push_back({via[i],!forward});
            i=parent[i];
        }
        std::reverse(path.begin(),path.end());
        std::cout<<"{\"seed\":["<<i/N<<","<<i%N<<"],\"edges\":[";
        for(size_t k=0;k<path.size();++k){
            if(k)std::cout<<",";
            writeEdge(path[k].first,path[k].second);
        }
        std::cout<<"]}";
    };
    int gained=0,firstNew=-1;
    while(!q.empty()){
        int from=q.front();q.pop();
        int f=from/N,x=from%N;
        for(auto [ei,dir]:adjacent[f]){
            const auto& e=edges[ei];
            int g=dir==1?e.g:e.f, y=dir==1?add(x,e.shift):sub(x,e.shift);
            int to=g*N+y;
            if(via[to]!=unseen)continue;
            parent[to]=from;
            via[to]=ei;
            ++gained;
            if(firstNew<0)firstNew=to;
            if(flags[to]==2){
                std::cout<<"{\"type\":\"exterior\",\"target\":["<<g<<","<<y
                  <<"],\"path\":";writePath(to);
                std::cout<<",\"identities\":"<<edges.size()<<"}\n";
                return 0;
            }
            q.push(to);
            if(++count[g]>27){
                std::cout<<"{\"type\":\"capacity\",\"plane\":"<<g<<",\"members\":[";
                bool first=true;
                for(int p=0;p<N;++p)if(via[g*N+p]!=unseen){
                    if(!first)std::cout<<",";
                    first=false;std::cout<<"{\"point\":"<<p<<",\"path\":";
                    writePath(g*N+p);std::cout<<"}";
                }
                std::cout<<"],\"identities\":"<<edges.size()<<"}\n";
                return 0;
            }
        }
    }
    std::cout<<"{\"type\":\"bounded\",\"alignments\":"<<considered.size()
             <<",\"identities\":"<<edges.size()<<",\"new_members\":"<<gained;
    if(firstNew>=0){std::cout<<",\"first_new\":["<<firstNew/N<<","<<firstNew%N<<"],\"path\":";writePath(firstNew);}
    std::cout<<"}\n";
}
