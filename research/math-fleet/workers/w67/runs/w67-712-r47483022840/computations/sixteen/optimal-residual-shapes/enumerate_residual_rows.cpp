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
using Rows = std::array<Mask,capacity>;

struct Census {
    int n, target, edges = 0;
    Mask full;
    std::array<Rows,capacity> link{};
    std::array<std::vector<unsigned char>,capacity> maximum;
    std::array<std::vector<Mask>,capacity> legal;
    Rows chosen{}, first_bad{};
    std::uint64_t nodes = 0, total = 0, forced_exact = 0, triangle_exact = 0, near_blocks = 0;
    std::uint64_t hole_profile = 0, reconstruct = 0;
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
            for (Mask S=1; S<=full; ++S) {
                int j=std::countr_zero(S);
                Mask T=S&(S-1);
                int skip=maximum[i][T];
                int take=j==i ? 0 : 1+maximum[i][T & ~link[i][j]];
                maximum[i][S]=std::max(skip,take);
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
        Rows blank{};
        int n3=0, n4=0, components=0;
        bool all_five=true, wedge_equal=true, triangle_equal=true, recoverable=true;
        int holes=0, out5=0, out6=0;
        for (int i=0;i<n;++i) {
            for (int j=0;j<n;++j) if (i!=j && !(chosen[i]>>j&1) && !(chosen[j]>>i&1)) blank[i]|=1u<<j;
            n3+=std::popcount(blank[i])==3;
            n4+=std::popcount(blank[i])==4;
            out5+=std::popcount(chosen[i])==5;
            out6+=std::popcount(chosen[i])==6;
        }
        for (Mask left=full; left;) {
            Mask front=left & -left, seen=0;
            while (front) {
                int v=std::countr_zero(front);
                seen|=1u<<v;
                front=(front|blank[v])&~seen;
            }
            all_five &= std::popcount(seen)==5;
            ++components;
            left &= ~seen;
        }
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) for (int k=j+1;k<n;++k) {
            int b=((blank[i]>>j)&1)+((blank[i]>>k)&1)+((blank[j]>>k)&1);
            bool edge=link[i][j]>>k&1;
            bool fork=(chosen[i]>>j & chosen[i]>>k & 1)
                || (chosen[j]>>i & chosen[j]>>k & 1) || (chosen[k]>>i & chosen[k]>>j & 1);
            if (edge&&fork) throw std::runtime_error("forbidden fork");
            bool hole=!edge&&!fork;
            holes+=hole;
            wedge_equal &= (!hole || b>=2);
            triangle_equal &= (b!=3 || hole);
            recoverable &= (hole==(b==3));
        }
        bool near=(n==15 && all_five && components==3 && n3==2 && n4==13);
        forced_exact+=wedge_equal;
        triangle_exact+=triangle_equal;
        near_blocks+=near;
        hole_profile+=(n==15 ? holes==27 && out5==14 && out6==1 : holes==21);
        reconstruct+=recoverable;
        if (row_file) {
            *row_file << input_index;
            for (int i=0;i<n;++i) *row_file << '\t' << chosen[i];
            *row_file << '\n';
        }
        if (first_bad[0]==0 && (!wedge_equal || !triangle_equal || (n==15 && !near))) first_bad=chosen;
    }

    void visit(const Rows& allowed, Mask undecided, int fixed) {
        ++nodes;
        int sum=fixed;
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p);
            sum+=maximum[i][allowed[i]];
        }
        if (sum<target) return;
        if (!undecided) { check(); return; }
        int slack=sum-target, pivot=-1, smallest=std::numeric_limits<int>::max();
        for (Mask p=undecided; p; p&=p-1) {
            int i=std::countr_zero(p), options=0;
            int minimum=maximum[i][allowed[i]]-slack;
            for (Mask row:legal[i]) {
                if (std::popcount(row)<minimum) break;
                if ((row & ~allowed[i])==0 && ++options>=smallest) break;
            }
            if (options<smallest) { smallest=options; pivot=i; }
        }
        int minimum=maximum[pivot][allowed[pivot]]-slack;
        for (Mask row:legal[pivot]) {
            int size=std::popcount(row);
            if (size<minimum) break;
            if (row & ~allowed[pivot]) continue;
            Rows next=allowed;
            for (Mask p=row; p; p&=p-1) next[std::countr_zero(p)] &= ~(1u<<pivot);
            chosen[pivot]=row;
            visit(next,undecided & ~(1u<<pivot),fixed+size);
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
    std::cout<<"class\tnodes\torientations\tall_holes_wedges\tall_blank_triangles_holes\tthree_near_complete_blocks\texpected_profile\treconstructed_from_forks_and_blank_triangles\n";
    while (std::getline(std::cin,word)) {
        Census c(n,target,word,argc==4 ? &rows : nullptr,index);
        Rows allowed{};
        for (int i=0;i<n;++i) allowed[i]=c.full^(1u<<i);
        c.visit(allowed,c.full,0);
        if (!c.total) return 4;
        std::cout<<index<<'\t'<<c.nodes<<'\t'<<c.total<<'\t'<<c.forced_exact<<'\t'
                 <<c.triangle_exact<<'\t'<<c.near_blocks<<'\t'<<c.hole_profile<<'\t'<<c.reconstruct<<'\n';
        if (c.first_bad[0]) {
            std::cerr<<"counterexample "<<index;
            for (int i=0;i<n;++i) std::cerr<<' '<<c.first_bad[i];
            std::cerr<<'\n';
        }
        ++index;
    }
}
