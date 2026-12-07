#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
constexpr unsigned capacity = 16;
int forks(int degree) { return degree*(degree-1)/2; }
using Rows = std::array<Mask,capacity>;

struct Census {
    int n, target, edges = 0;
    Mask full;
    std::array<Rows,capacity> link{};
    std::array<std::vector<unsigned char>,capacity> maximum;
    std::array<std::vector<Mask>,capacity> legal, optimum;
    Rows chosen{};
    std::uint64_t nodes = 0, total = 0;
    std::ostream *row_file;
    int input_index;

    Census(int n, int bound, const std::string& word, std::ostream *file, int ix)
        : n(n), target(bound), full((1u<<n)-1), row_file(file), input_index(ix) {
        int at = 0;
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) for (int k=j+1;k<n;++k) {
            char digit=word.at(at++);
            if (digit=='0') continue;
            if (digit!='1') throw std::runtime_error("bad input word");
            ++edges;
            link[i][j]|=1u<<k; link[i][k]|=1u<<j;
            link[j][i]|=1u<<k; link[j][k]|=1u<<i;
            link[k][i]|=1u<<j; link[k][j]|=1u<<i;
        }
        if (static_cast<unsigned>(at)!=word.size()) throw std::runtime_error("bad edge index");
        for (int i=0;i<n;++i) {
            maximum[i].resize(full+1);
            optimum[i].resize(full+1);
            for (Mask S=1; S<=full; ++S) {
                int j=std::countr_zero(S);
                Mask T=S&(S-1);
                int skip=maximum[i][T];
                int take=j==i ? 0 : 1+maximum[i][T & ~link[i][j]];
                maximum[i][S]=std::max(skip,take);
                optimum[i][S]=take>skip ? ((1u<<j)|optimum[i][T & ~link[i][j]]) : optimum[i][T];
                if (maximum[i][S]==std::popcount(S)) legal[i].push_back(S);
            }
            legal[i].push_back(0);
            std::sort(legal[i].begin(),legal[i].end(),[](Mask a,Mask b){
                return std::popcount(a)>std::popcount(b);
            });
        }
    }

    void check() {
        ++total;
        if (row_file) {
            *row_file << input_index;
            for (int i=0;i<n;++i) *row_file << '\t' << chosen[i];
            *row_file << '\n';
        }
    }

    bool feasible(Rows allowed, Mask undecided, int fixed) {
        int sum=fixed;
        Rows rows{};
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p);
            rows[i]=optimum[i][allowed[i]];
            sum+=forks(std::popcount(rows[i]));
        }
        if (sum<target) return false;
        int a=-1,b=-1,rank=-1;
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p);
            for (Mask t=rows[i]&undecided&(~0u<<(i+1)); t;t&=t-1) {
                int j=std::countr_zero(t);
                if (!(rows[j]>>i&1)) continue;
                int x=maximum[i][allowed[i]]-maximum[i][allowed[i]&~(1u<<j)];
                int y=maximum[j][allowed[j]]-maximum[j][allowed[j]&~(1u<<i)];
                int w=100*(x&&y)+x+y;
                if (w>rank) { rank=w;a=i;b=j; }
            }
        }
        if (a<0) return true;
        allowed[b]&=~(1u<<a);
        if (feasible(allowed,undecided,fixed)) return true;
        allowed[b]|=1u<<a;
        allowed[a]&=~(1u<<b);
        return feasible(allowed,undecided,fixed);
    }
    void visit(const Rows& allowed, Mask undecided, int fixed) {
        ++nodes;
        int sum=fixed;
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p);
            sum+=forks(maximum[i][allowed[i]]);
        }
        if (sum<target || !feasible(allowed,undecided,fixed)) return;
        if (!undecided) { check(); return; }
        int slack=sum-target, pivot=-1, smallest=std::numeric_limits<int>::max();
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p), options=0;
            int minimum=forks(maximum[i][allowed[i]])-slack;
            for (Mask row:legal[i]) {
                if (forks(std::popcount(row))<minimum) break;
                if ((row & ~allowed[i])==0 && ++options>=smallest) break;
            }
            if (options<smallest) { smallest=options; pivot=i; }
        }
        int minimum=forks(maximum[pivot][allowed[pivot]])-slack;
        for (Mask row:legal[pivot]) {
            int size=std::popcount(row);
            if (forks(size)<minimum) break;
            if (row & ~allowed[pivot]) continue;
            Rows next=allowed;
            for (Mask p=row; p; p&=p-1) next[std::countr_zero(p)] &= ~(1u<<pivot);
            chosen[pivot]=row;
            visit(next,undecided & ~(1u<<pivot),fixed+forks(size));
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    int n=std::stoi(argv[1]), target=std::stoi(argv[2]);
    if (n<3 || n>static_cast<int>(capacity)) return 3;
    std::string word;
    int index=0;
    std::ofstream rows;
    if (argc==4) { rows.open(argv[3]); if (!rows) return 5; }
    std::cout<<"class\tnodes\torientations\n";
    while (std::getline(std::cin,word)) {
        Census c(n,target,word,argc==4 ? &rows : nullptr,index);
        Rows allowed{};
        for (int i=0;i<n;++i) allowed[i]=c.full^(1u<<i);
        c.visit(allowed,c.full,0);
        std::cout<<index<<'\t'<<c.nodes<<'\t'<<c.total<<'\n';
        ++index;
    }
}
