// Delete a physical visit when every world whose current proof uses it has a replacement.
// Per-world events are an upper bound computed on the full input tape. Every replacement
// rechecks its antecedents on the surviving tape and ends at opposite signs of one atom.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Index = std::uint16_t;
constexpr int columns = 2080;
constexpr Index absent = std::numeric_limits<Index>::max();

template<class T> T read_value(std::istream& input) {
    T result{};
    if (!input.read(reinterpret_cast<char*>(&result), sizeof(result))) throw std::runtime_error("short input");
    return result;
}

struct Clause {
    Index size;
    std::array<Index,4> lit;
};

struct World {
    std::vector<Index> seed;
    std::vector<std::uint32_t> events;
    std::vector<Index> support;
};

struct Search {
    std::vector<Clause> visits;
    std::vector<World> worlds;
    std::vector<std::uint8_t> allowed;
    std::vector<std::vector<Index>> users;
    std::vector<int> uses;
    std::vector<Index> blocking_world;
    std::array<Index,columns> source;
    std::array<int,columns> last_fact{};
    std::vector<int> last_pos;
    int proof_serial=0;
    long long num_events=0,probes=0,replaced=0,skipped=0;

    explicit Search(std::istream &input) {
        int count=read_value<std::uint32_t>(input);
        int kinds=read_value<std::uint32_t>(input);
        int length=read_value<std::uint32_t>(input);
        if(count!=17329 || kinds!=8779 || length>52664 || length==0) throw std::runtime_error("wrong dimensions");
        std::vector<Clause> rows;
        for(int i=0;i<kinds;++i) {
            Clause row;
            row.size=read_value<Index>(input);
            for(auto& lit:row.lit) lit=read_value<Index>(input);
            assert(row.size>0 && row.size<=4);
            for(int d=0;d<row.size;++d) assert(row.lit[d]<columns);
            rows.push_back(row);
        }
        for(int i=0;i<length;++i) visits.push_back(rows.at(read_value<Index>(input)));
        worlds.resize(count);
        for(auto& w:worlds) {
            int n=read_value<Index>(input);
            w.seed.reserve(n);
            for(int i=0;i<n;++i) w.seed.push_back(read_value<Index>(input));
        }
        assert(input.peek()==std::char_traits<char>::eof());
        allowed.assign(length,1);users.resize(length);uses.resize(length);last_pos.resize(length);
        blocking_world.assign(length,absent);
    }

    void prefilter(World& w,int window) {
        std::array<std::uint8_t,columns> known{},given{};
        for(int l:w.seed) { given[l]=known[l]=1; assert(!known[l^1]); }
        int first=-1;
        for(int p=0;p<int(visits.size());++p) {
            if(first>=0 && p>first+window)break;
            const Clause& c=visits[p];
            int missing=0,which=0;
            for(int d=0;d<c.size;++d)if(!known[c.lit[d]^1]) {++missing;which=d;}
            if(missing>1)continue;
            int directions=0;
            for(int d=0;d<c.size;++d) {
                if((missing && d!=which) || given[c.lit[d]])continue;
                directions|=1<<d;
            }
            if(!directions)continue;
            w.events.push_back((static_cast<std::uint32_t>(p)<<4)|directions);
            for(int d=0;d<c.size;++d)if(directions&(1<<d)) {
                int l=c.lit[d];
                known[l]=1;
                if(first<0 && known[l^1])first=p;
            }
        }
        if(first<0)throw std::runtime_error("original world has no conflict");
        num_events+=w.events.size();
    }

    bool proof(const World& w,std::vector<Index>& support) {
        ++probes;
        source.fill(absent);
        for(Index l:w.seed)source[l]=0;
        for(auto packed:w.events) {
            int p=packed>>4;
            if(!allowed[p])continue;
            const Clause& c=visits[p];
            int mask=packed&15;
            for(int d=0;d<c.size;++d)if(mask&(1<<d)) {
                Index l=c.lit[d];
                if(source[l]!=absent)continue;
                bool ok=true;
                // p+1 is the current step, and cannot justify another direction of this same row.
                for(int e=0;e<c.size;++e)if(e!=d && source[c.lit[e]^1]>=p+1) {ok=false;break;}
                if(!ok)continue;
                source[l]=static_cast<Index>(p+1);
                if(source[l^1]!=absent) {
                    backward(l,support);
                    return true;
                }
            }
        }
        return false;
    }

    void backward(Index witness,std::vector<Index>& support) {
        ++proof_serial;
        support.clear();
        std::vector<Index> stack={witness,static_cast<Index>(witness^1)};
        while(!stack.empty()) {
            Index l=stack.back();stack.pop_back();
            if(last_fact[l]==proof_serial)continue;
            last_fact[l]=proof_serial;
            Index producer=source[l];
            assert(producer!=absent);
            if(producer==0)continue;
            int p=producer-1;
            if(last_pos[p]!=proof_serial) {support.push_back(static_cast<Index>(p));last_pos[p]=proof_serial;}
            const Clause& c=visits[p];
            for(int d=0;d<c.size;++d)if(c.lit[d]!=l) {
                Index antecedent=c.lit[d]^1;
                assert(source[antecedent]<producer);
                stack.push_back(antecedent);
            }
        }
        std::sort(support.begin(),support.end());
    }

    bool scalar_conflict_without(const World& w, Index omitted) const {
        std::array<std::uint8_t,columns> facts{};
        for(Index l:w.seed)facts[l]=1;
        for(int p=0;p<int(visits.size());++p) {
            if(!allowed[p] || p==omitted)continue;
            const auto& clause=visits[p];
            int missing=0,which=0;
            for(int d=0;d<clause.size;++d)if(!facts[clause.lit[d]^1]) {++missing;which=d;}
            if(missing==0)return true; // All literals of the row were false on this world.
            if(missing==1)facts[clause.lit[which]]=1;
        }
        return false;
    }

    int verify_essential(const char* filename) const {
        std::ofstream stream(filename,std::ios::binary);
        std::vector<int> distinct(worlds.size());
        int tested=0;
        for(int p=0;p<int(visits.size());++p)if(allowed[p]) {
            Index w=blocking_world[p];
            if(w>=worlds.size())throw std::runtime_error("no candidate blocking world");
            if(scalar_conflict_without(worlds[w],static_cast<Index>(p)))
                throw std::runtime_error("blocked world still has a conflict in direct scalar replay");
            stream.write(reinterpret_cast<const char*>(&w),sizeof(w));
            ++distinct[w];++tested;
        }
        int witnesses=std::count_if(distinct.begin(),distinct.end(),[](int n){return n>0;});
        std::cout<<"ESSENTIAL retained="<<tested<<" individual_deletions_verified="<<tested
                 <<" distinct_blocking_worlds="<<witnesses<<std::endl;
        return tested;
    }

    int execute(int window,int salt) {
        for(int w=0;w<int(worlds.size());++w) {
            auto& s=worlds[w];prefilter(s,window);
            if(!proof(s,s.support))throw std::runtime_error("prefilter lost original proof");
            for(Index p:s.support){users[p].push_back(static_cast<Index>(w));++uses[p];}
        }
        int initial=std::count_if(uses.begin(),uses.end(),[](int n){return n>0;});
        std::cout<<"BASE worlds="<<worlds.size()<<" visits="<<visits.size()<<" support="<<initial<<" events="<<num_events<<std::endl;
        std::vector<Index> order(visits.size());
        std::iota(order.begin(),order.end(),0);
        std::shuffle(order.begin(),order.end(),std::mt19937(salt));
        // An initially unused visit can serve as a replacement for more expensive proof paths.
        std::stable_sort(order.begin(),order.end(),[&](Index a,Index b){
            int x=uses[a]?uses[a]:1000000;
            int y=uses[b]?uses[b]:1000000;
            return x<y;
        });
        int removed=0,tested=0;
        std::vector<int> seen(worlds.size(),-1);
        for(Index p:order) {
            allowed[p]=0;
            std::vector<std::pair<Index,std::vector<Index>>> changed;
            bool good=true;
            for(Index w:users[p]) {
                if(seen[w]==p)continue;
                seen[w]=p;
                auto& old=worlds[w].support;
                if(!std::binary_search(old.begin(),old.end(),p))continue;
                std::vector<Index> replacement;
                if(!proof(worlds[w],replacement)) {blocking_world[p]=w;good=false;break;}
                changed.emplace_back(w,std::move(replacement));
            }
            if(good) {
                assert(int(changed.size())==uses[p]);
                if(changed.empty())++skipped;
                ++removed;replaced+=changed.size();
                for(auto& entry:changed) {
                    Index w=entry.first;
                    auto& old=worlds[w].support;
                    auto& next=entry.second;
                    for(Index x:old)--uses[x];
                    for(Index x:next) {
                        ++uses[x];
                        if(!std::binary_search(old.begin(),old.end(),x)) users[x].push_back(w);
                    }
                    old.swap(next);
                }
                assert(uses[p]==0);
            } else allowed[p]=1;
            if(++tested%5000==0)std::cout<<"PROGRESS checked="<<tested<<" removed="<<removed<<" probes="<<probes<<std::endl;
        }
        for(const World& w:worlds) {
            std::vector<Index> proof_again;
            if(!proof(w,proof_again))throw std::runtime_error("final world replay failed");
        }
        return removed;
    }
};

int main(int argc,char**argv) {
    if(argc!=5 && argc!=6)throw std::runtime_error("input output window seed [blocking worlds]");
    std::ifstream input(argv[1],std::ios::binary);
    Search s(input);
    int n=s.execute(std::stoi(argv[3]),std::stoi(argv[4]));
    if(argc==6) {
        if(std::stoi(argv[3])<int(s.visits.size()))throw std::runtime_error("full horizon required");
        s.verify_essential(argv[5]);
    }
    std::ofstream out(argv[2],std::ios::binary);
    out.write(reinterpret_cast<const char*>(s.allowed.data()),s.allowed.size());
    std::cout<<"DONE retained="<<s.allowed.size()-n<<" removed="<<n<<" worlds="<<s.worlds.size()
             <<" events="<<s.num_events<<" probes="<<s.probes<<" replaced="<<s.replaced<<" unused="<<s.skipped<<std::endl;
}
