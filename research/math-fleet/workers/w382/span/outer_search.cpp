#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

// An edge of the incompatibility relation is a crossing progression at a,a+g,a+2g,a+3g.
// Its two masks lie in [0,width) and [45,45+width). All offsets are zero-based.
using Mask = std::uint64_t;
using Bits = std::vector<Mask>;
struct Edge {
    int origin, step, right_index;
    Mask left, right;
};

class Catalogue {
public:
    explicit Catalogue(int width, int threshold=19, bool use_verified_caps=false, std::size_t sample_stride=0)
        : caps(width+1), triples(width), n(width), stride(sample_stride) {
        for (unsigned m=0; m<(1U<<17); ++m) {
            bool valid=true;
            for (int step=1; step<=5; ++step)
                if (m & (m>>step) & (m>>(2*step)) & (m>>(3*step))) {valid=false;break;}
            if (valid) {
                int w=std::bit_width(m);
                caps[w]=std::max(caps[w],std::popcount(m));
            }
        }
        for (int w=1; w<=17; ++w) caps[w]=std::max(caps[w-1],caps[w]);
        for (int w=18; w<=n; ++w) {
            caps[w]=w;
            for (int t=1; t<=17; ++t) caps[w]=std::min(caps[w],caps[t]+caps[w-t]);
        }
        if (use_verified_caps) {
            // The W128 SmallBank31 and Compact32 theorems certify these suffix caps.
            const int verified[] = {0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,
                                    13,13,14,14,15,15,16,17,17,18,18,18};
            for (int j=0;j<=std::min(n,32);++j) caps[j]=verified[j];
            for (int j=33;j<=n;++j)
                for (int t=1;t<j;++t) caps[j]=std::min(caps[j],caps[t]+caps[j-t]);
        }
        for (int i=0; i<n; ++i)
            for (int d=1; 3*d<=i; ++d)
                triples[i].push_back((Mask{1}<<(i-d))|(Mask{1}<<(i-2*d))|(Mask{1}<<(i-3*d)));
        visit(0,0,threshold);
    }
    Bits profiles;
    std::uint64_t nodes=0, exact_seen=0;
private:
    std::vector<int> caps;
    std::vector<Bits> triples;
    int n;
    std::size_t stride;
    void visit(int i, Mask mask, int need) {
        ++nodes;
        if (caps[n-i]<need) return;
        if (i==n) {
            if (!stride) profiles.push_back(mask);
            else if (need==0 && exact_seen++ % stride==0) profiles.push_back(mask);
            return;
        }
        bool ok=true;
        for (Mask triple:triples[i]) if ((mask&triple)==triple) {ok=false;break;}
        if (ok) visit(i+1,mask|(Mask{1}<<i),need-1);
        visit(i+1,mask,need);
    }
};

class OuterSearch {
public:
    OuterSearch(int width, const Bits &profiles) : n(width), rows(profiles), words((rows.size()+63)/64), done(words), temp(words), live(words) {
        std::map<Mask,int> indices;
        for (int d=1; 3*d<45+n; ++d) for (int a=0; a+3*d<45+n; ++a) {
            Mask l=0,r=0; bool inside=true;
            for (int t=0; t<4; ++t) {
                int x=a+t*d;
                if (x<n) l|=Mask{1}<<x;
                else if (x>=45) r|=Mask{1}<<(x-45);
                else inside=false;
            }
            if (!inside||!l||!r) continue;
            auto [it,added]=indices.emplace(r,indices.size());
            if (added) {
                auto bits=members(r);
                std::size_t count=0;
                for (auto b:bits) count+=std::popcount(b);
                weights.push_back(count);
                right.push_back(std::move(bits));
            }
            edges.push_back({a,d,it->second,l,r});
        }
        std::sort(edges.begin(),edges.end(),[&](const Edge &a,const Edge &b){
            if (weights[a.right_index]!=weights[b.right_index]) return weights[a.right_index]>weights[b.right_index];
            if (a.left!=b.left) return a.left<b.left;
            if (a.step!=b.step) return a.step<b.step;
            return a.origin<b.origin;
        });
        for (int i=0;i<n;++i) columns.push_back(members(Mask{1}<<i));
    }

    void search(std::ostream &proof, std::ostream &survivors) {
        std::uint64_t count=0, open=0;
        for (std::size_t i=0; i<rows.size(); ++i) {
            if ((done[i/64]>>(i%64))&1) continue;
            Mask anchor=0;
            if (!blocked(rows[i],true)) {
                // Preserve all compatible right profiles for this left selector.
                for (std::size_t k=0;k<remaining;++k) {
                    const auto word=live[k];
                    for (Mask b=temp[word]; b; b&=b-1) {
                        auto j=64*word+std::countr_zero(b);
                        survivors<<rows[i]<<' '<<rows[j]<<'\n'; ++open;
                    }
                }
                continue;
            }
            for (auto k:chosen) anchor|=edges[k].left;
            for (int b=0; b<n; ++b) {
                const Mask point=Mask{1}<<b;
                if ((anchor & point) && blocked(anchor^point,false)) anchor^=point;
            }
            if (!blocked(anchor,true)) throw std::logic_error("anchor lost its certificate");
            std::vector<int> sites;
            for (Mask b=anchor; b; b&=b-1) sites.push_back(std::countr_zero(b));
            for (std::size_t w=0; w<words; ++w) {
                Mask v=~Mask{0};
                for (int x:sites) v&=columns[x][w];
                done[w]|=v;
            }
            proof<<anchor;
            for (auto j:chosen) proof<<' '<<(128*edges[j].step+edges[j].origin);
            proof<<'\n';
            if (++count%500==0) {
                proof.flush(); survivors.flush();
                std::cerr<<"left "<<i<<" of "<<rows.size()<<", anchors "<<count<<", feasible pairs "<<open<<'\n';
            }
        }
        std::size_t covered=0;
        for (auto b:done) covered+=std::popcount(b);
        std::cerr<<"complete: profiles="<<rows.size()<<" covered="<<covered<<" anchors="<<count<<" compatible_pairs="<<open<<'\n';
    }
private:
    int n;
    const Bits &rows;
    std::size_t words, remaining=0;
    Bits done,temp;
    std::vector<std::size_t> live, weights,chosen;
    std::vector<Bits> right,columns;
    std::vector<Edge> edges;
    Bits members(Mask mask) const {
        Bits bits(words);
        for (std::size_t i=0; i<rows.size(); ++i) if ((rows[i]&mask)==mask) bits[i/64]|=Mask{1}<<(i%64);
        return bits;
    }
    bool blocked(Mask mask, bool record) {
        std::fill(temp.begin(),temp.end(),~Mask{0});
        if (rows.size()%64) temp.back()=(Mask{1}<<(rows.size()%64))-1;
        for (std::size_t i=0;i<words;++i) live[i]=i;
        remaining=words;
        chosen.clear();
        for (std::size_t i=0; i<edges.size() && remaining; ++i) {
            const Edge &e=edges[i];
            if ((mask&e.left)!=e.left) continue;
            std::size_t next=0;
            bool changes=false;
            const Bits &deny=right[e.right_index];
            for (std::size_t j=0; j<remaining; ++j) {
                auto w=live[j]; Mask old=temp[w], v=old&~deny[w];
                temp[w]=v;
                if (v!=old) changes=true;
                if (v) live[next++]=w;
            }
            if (record && changes) chosen.push_back(i);
            remaining=next;
        }
        return remaining==0;
    }
};

int main(int argc,char **argv) {
    if (argc==6 && std::string(argv[1])=="--sample") {
        int width=std::stoi(argv[2]), population=std::stoi(argv[3]), stride=std::stoi(argv[4]);
        if (width<17 || width>45 || population<1 || population>width || stride<1) return 2;
        Catalogue catalogue(width,population,true,stride);
        std::ofstream output(argv[5]);
        for (Mask m:catalogue.profiles) output<<m<<'\n';
        std::cerr<<catalogue.nodes<<" visited nodes, "<<catalogue.exact_seen
                 <<" exact masks, "<<catalogue.profiles.size()<<" sampled\n";
        return output?0:1;
    }
    if (argc==5 && std::string(argv[1])=="--catalogue") {
        int width=std::stoi(argv[2]), threshold=std::stoi(argv[3]);
        if (width<17 || width>45 || threshold<1 || threshold>width) return 2;
        Catalogue catalogue(width,threshold,true,1);
        std::sort(catalogue.profiles.begin(),catalogue.profiles.end());
        std::ofstream output(argv[4],std::ios::binary);
        std::size_t count=0;
        for (Mask m:catalogue.profiles) {
            if (std::popcount(m)!=threshold) continue;
            for (int byte=0;byte<8;++byte) output.put(static_cast<char>((m>>(8*byte))&255));
            ++count;
        }
        std::cerr<<catalogue.nodes<<" visited nodes, "<<count<<" exact masks\n";
        return output?0:1;
    }
    if (argc!=4) return 2;
    const int width=std::stoi(argv[1]);
    if (width<33 || width>45) throw std::invalid_argument("width must be in [33,45]");
    Catalogue c(width);
    std::cerr<<"enumerated "<<c.profiles.size()<<" profiles in "<<c.nodes<<" nodes\n";
    std::ofstream proof(argv[2]), survivors(argv[3]);
    if (!proof || !survivors) throw std::runtime_error("output is unavailable");
    OuterSearch(width,c.profiles).search(proof,survivors);
    return (proof && survivors)?0:1;
}
