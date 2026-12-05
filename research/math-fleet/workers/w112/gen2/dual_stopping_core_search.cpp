#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = unsigned;
using Boundary = std::bitset<4096>;

struct Search {
    const int k, limit;
    const Mask board;
    std::vector<int> row;
    std::vector<unsigned char> degree, excluded;
    std::vector<Boundary> basis;
    std::vector<Mask> chosen, encountered;
    std::uint64_t nodes = 0, cap, tight = 0, dependent = 0;
    bool interrupted = false;

    Search(int rank, int bound, std::uint64_t budget)
        : k(rank), limit(bound), board((1u << bound)-1), row(1u << bound,-1),
          degree(1u << bound), excluded(1u << bound), cap(budget) {
        int count=0;
        for (Mask x=0;x<=board;++x)
            if (__builtin_popcount(x)==k-1) row[x]=count++;
        if (count>4096) std::abort();
        basis.resize(count);
    }

    static Mask low(Mask x) {return x & -x;}
    template <class F> static void facets(Mask f,F action) {
        for(Mask b=f;b;b-=low(b)) action(f^low(b));
    }

    int independent_pivot(Mask f, Boundary &v) const {
        facets(f,[&](Mask r){v.set(row[r]);});
        while (v.any()) {
            int i=(int)v._Find_first();
            if (basis[i].none()) return i;
            v^=basis[i];
        }
        return -1;
    }

    void add(Mask f) {
        chosen.push_back(f); ++excluded[f];
        facets(f,[&](Mask r){if(!degree[r]) encountered.push_back(r);++degree[r];});
    }

    void remove(Mask f,std::size_t old) {
        facets(f,[&](Mask r){--degree[r];});
        encountered.resize(old); --excluded[f]; chosen.pop_back();
    }

    bool solve(int vertices) {
        if(++nodes>cap){interrupted=true;return false;}
        const int remain=limit-(int)chosen.size();
        std::vector<Mask> selected;
        int opened=0,best=limit+1;
        const Mask active=(1u<<vertices)-1;
        for(Mask r:encountered) if(degree[r]==1) {
            ++opened;
            std::vector<Mask> options;
            for(Mask a=active & ~r; a; a-=low(a)) {
                Mask f=r|low(a);
                if(!excluded[f]) options.push_back(f);
            }
            if (vertices<limit) options.push_back(r|(1u<<vertices));
            if((int)options.size()<best){best=options.size();selected.swap(options);}
        }
        if(!opened) return true;
        if(best==0 || opened>k*remain){++tight;return false;}
        // A remaining facet shares at most k ridges with all current open ridges.
        // For choosing the next facet, additions which close more open ridges first
        // are tried first. This affects only order.
        auto gain=[&](Mask f){int v=0;facets(f,[&](Mask r){v+=(degree[r]==1)-(degree[r]==0);});return v;};
        std::stable_sort(selected.begin(),selected.end(),[&](Mask a,Mask b){
            bool af=bool(a&~active),bf=bool(b&~active);
            return af!=bf ? !af : gain(a)>gain(b);
        });
        std::size_t undo=0;
        for(Mask f:selected) {
            Boundary v; int pivot=independent_pivot(f,v);
            if(pivot>=0) {
                std::size_t old=encountered.size();basis[pivot]=v;
                add(f);
                if(solve(vertices+bool(f&~active)))return true;
                remove(f,old);basis[pivot].reset();
            } else ++dependent;
            if(interrupted)break;
            // Among all target facets on this open ridge, branch by the first
            // one present. A previously unused vertex is the final choice.
            ++excluded[f]; ++undo;
        }
        for(std::size_t i=0;i<undo;++i)--excluded[selected[i]];
        return false;
    }

    bool run() {
        const Mask seed=(1u<<(k-1))-1;
        for(int j=0;j<3;++j) {
            Mask f=seed|(1u<<(k-1+j));Boundary v;
            int i=independent_pivot(f,v);
            if(i<0)std::abort();
            basis[i]=v;add(f);
        }
        return solve(k+2);
    }
};
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    Search s(std::atoi(argv[1]),std::atoi(argv[2]),std::strtoull(argv[3],nullptr,10));
    bool found=s.run();
    std::cout<<"{\"rank\":"<<s.k<<",\"limit\":"<<s.limit<<",\"nodes\":"<<s.nodes
             <<",\"cutoffs\":"<<s.tight<<",\"dependent\":"<<s.dependent<<",\"state\":\""
             <<(found?"found":s.interrupted?"budget":"excluded")<<"\",\"facets\":[";
    if(found)for(std::size_t i=0;i<s.chosen.size();++i){if(i)std::cout<<',';std::cout<<s.chosen[i];}
    std::cout<<"]}\n";
    return s.interrupted?3:0;
}
