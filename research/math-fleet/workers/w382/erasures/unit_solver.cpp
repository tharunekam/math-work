#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

// Four-term-progression-free subsets of [0,90), with [0,45) fixed exactly.
using Mask = std::uint64_t;
constexpr Mask half = (Mask{1} << 45) - 1;
struct Window { Mask left, right; int cap; };
struct Residual { Mask right; int cap, origin; };

std::vector<Window> windows() {
    const std::array<std::pair<int,int>,4> bank = {{{4,3},{12,8},{18,11},{24,14}}};
    std::vector<Window> result;
    for (auto [width,cap] : bank) {
        for (int step=1;(width-1)*step<90;++step) {
            for (int start=0;start+(width-1)*step<90;++start) {
                Mask left=0,right=0;
                for (int j=0;j<width;++j) {
                    int i=start+j*step;
                    if (i<45) left |= Mask{1}<<i;
                    else right |= Mask{1}<<(i-45);
                }
                if (right) result.push_back({left,right,cap});
            }
        }
    }
    return result;
}

struct Node {
    int column=-1,positive=-1,negative=-1,denominator=1;
    std::vector<int> rows;
};

class Search {
public:
    Search(const std::vector<Window>& source, Mask left, int suffix,
           unsigned attempts, unsigned limit)
        : target(suffix), trials(attempts), budget(limit), random(left ^ (left>>32)) {
        std::map<Mask,Residual> by_mask;
        for (std::size_t i=0;i<source.size();++i) {
            const auto &r=source[i];
            int cap=r.cap-std::popcount(r.left&left);
            if (cap>=std::popcount(r.right)) continue;
            auto it=by_mask.find(r.right);
            if (it==by_mask.end() || cap<it->second.cap)
                by_mask[r.right]={r.right,cap,static_cast<int>(i)};
        }
        for (const auto &[mask,row] : by_mask) active.push_back(row);
        visit(0,0);
    }
    std::vector<Node> tree;
    std::size_t leaves=0;
    void write(std::ostream& o,int i=0) const {
        const Node& n=tree[i];
        if (n.column>=0) {
            o<<"[\"s\","<<n.column<<',';
            write(o,n.positive);o<<',';write(o,n.negative);o<<']';
        } else {
            o<<"[\"l\","<<n.denominator<<",[";
            for (std::size_t j=0;j<n.rows.size();++j) {
                if (j) o<<',';
                o<<n.rows[j];
            }
            o<<"]]";
        }
    }
private:
    std::vector<Residual> active;
    int target;
    unsigned trials,budget;
    std::mt19937 random;

    int leaf(int index,int denominator,std::vector<int> rows) {
        tree[index].denominator=denominator;
        tree[index].rows=std::move(rows);
        ++leaves;
        return index;
    }

    int visit(Mask yes,Mask no) {
        if (tree.size()>=budget) throw std::runtime_error("proof node budget reached");
        const int here=static_cast<int>(tree.size());
        tree.emplace_back();
        Mask available=half&~(yes|no), forced_off=0;
        std::vector<int> mandatory;
        std::vector<Residual> options;
        options.reserve(active.size());
        for (const auto &r : active) {
            int cap=r.cap-std::popcount(r.right&yes);
            if (cap<0) return leaf(here,0,{r.origin});
            Mask sites=r.right&available;
            if (cap==0) {
                if (sites&~forced_off) {
                    forced_off|=sites;
                    mandatory.push_back(r.origin);
                }
            } else if (cap<std::popcount(sites)) options.push_back({sites,cap,r.origin});
        }
        available&=~forced_off;
        for (auto &r : options) r.right&=available;
        std::erase_if(options,[](const Residual& r){return std::popcount(r.right)<=r.cap;});

        const int selected=std::popcount(yes);
        for (unsigned t=0;t<trials;++t) {
            Mask open=available;
            int allowance=0;
            auto proof=mandatory;
            while (selected+std::popcount(open)+allowance>target) {
                const Residual* choice=nullptr;
                double best=0;
                for (const auto &r : options) {
                    int n=std::popcount(r.right&open), gain=n-r.cap;
                    if (gain<=0) continue;
                    double score=gain+.002*n;
                    if (t) score=gain*(.55+.9*std::generate_canonical<double,24>(random))/(1+.02*r.cap);
                    if (score>best) {best=score;choice=&r;}
                }
                if (!choice) break;
                open&=~choice->right;
                allowance+=choice->cap;
                proof.push_back(choice->origin);
            }
            if (selected+std::popcount(open)+allowance<=target) return leaf(here,1,std::move(proof));
        }
        if (!available) throw std::logic_error("integer counterexample to the proposed suffix bound");
        std::array<double,45> scores{};
        for (const auto &r : options) {
            int size=std::popcount(r.right);
            double weight=static_cast<double>(size-r.cap)/(size*r.cap*r.cap);
            for (Mask v=r.right;v;v&=v-1) scores[std::countr_zero(v)]+=weight;
        }
        int column=std::countr_zero(available);
        for (Mask v=available;v;v&=v-1) {
            int j=std::countr_zero(v);
            if (scores[j]>scores[column]) column=j;
        }
        tree[here].column=column;
        const Mask bit=Mask{1}<<column;
        const int on=visit(yes|bit,no);
        const int off=visit(yes,no|bit);
        tree[here].positive=on;
        tree[here].negative=off;
        return here;
    }
};

int main(int argc,char** argv) {
    if (argc!=5) {
        std::cerr<<"usage: unit_solver POPULATION DECIMAL-MASKS CERTIFICATES METRICS\n";
        return 2;
    }
    const int population=std::stoi(argv[1]);
    if (population<21 || population>24) return 2;
    std::ifstream input(argv[2]);
    std::ofstream proofs(argv[3]), metrics(argv[4]);
    if (!input || !proofs || !metrics) throw std::runtime_error("unable to open input or output");
    const auto rows=windows();
    std::size_t profiles=0,nodes=0,leaves=0,largest=0;
    Mask m=0;
    while (input>>m) {
        if (m>half || std::popcount(m)!=population) throw std::invalid_argument("incorrect left population");
        for (unsigned d=1;d<=14;++d)
            if (m&(m>>d)&(m>>(2*d))&(m>>(3*d))) throw std::invalid_argument("left interval contains a progression");
        Search result(rows,m,40-population,4,1000000);
        proofs<<'['<<m<<',';result.write(proofs);proofs<<"]\n";
        nodes+=result.tree.size();leaves+=result.leaves;
        largest=std::max(largest,result.tree.size());++profiles;
    }
    if (!input.eof() || !profiles) throw std::runtime_error("missing or malformed input");
    metrics<<"{\"profiles\":"<<profiles<<",\"nodes\":"<<nodes<<",\"leaves\":"<<leaves<<",\"largest\":"<<largest<<"}\n";
    return proofs && metrics ? 0 : 1;
}
