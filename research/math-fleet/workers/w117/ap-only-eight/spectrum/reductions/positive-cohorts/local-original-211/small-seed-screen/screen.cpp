#include "original_propagator.hpp"
#include <bitset>
#include <chrono>
#include <map>
using Board=std::array<uint64_t,5>;
struct Rem { int id; Clause g; Valuation assignment; };
int main(int argc,char **argv) {
    if(argc!=6) return 2;
    std::ifstream original(argv[1]),history(argv[2]),ids(argv[3]);
    Propagator prop;
    for(auto c:read_rows(original)) prop.insert(std::move(c));
    auto G=read_rows(history);
    if(prop.clauses.size()!=21602 || G.size()!=2191) return 3;
    std::vector<Rem> R;
    int id;
    while(ids>>id){ Rem s{id,G.at(id),{}}; if(!prop.propagate(s.g,s.assignment))return 4; R.push_back(std::move(s)); }
    if(R.empty()||R.size()>320) return 5;
    std::vector<int> lit;
    for(int i=1;i<=276;i++) {lit.push_back(i);if(std::string(argv[4])=="signed3")lit.push_back(-i);}
    const bool quad=std::string(argv[4])=="red4";
    const int cutoff=std::stoi(argv[5]);
    std::vector<Board> masks(lit.size());
    for(size_t i=0;i<lit.size();i++)for(size_t n=0;n<R.size();n++){
        int x=lit[i], v=R[n].assignment[std::abs(x)]*(x<0?-1:1);
        if(v>=0)masks[i][n/64]|=UINT64_C(1)<<(n%64);
    }
    std::map<unsigned,unsigned long long> hist,after;
    unsigned long long scanned=0,source_unsat=0;
    auto test=[&](const Clause& seed,const Board&m){
        unsigned n=0;for(auto word:m)n+=__builtin_popcountll(word);
        hist[n]++; if(n>unsigned(cutoff)) return;
        Valuation a;
        if(!prop.propagate(seed,a)){source_unsat++;return;}
        std::vector<int> left;
        scanned++;
        for(int k=0;k<5;k++)for(auto word=m[k];word;word &= word-1){
            unsigned p=64*k+__builtin_ctzll(word);
            auto g=R[p].g; g.insert(g.end(),seed.begin(),seed.end());
            if(prop.propagate(g,a))left.push_back(R[p].id);
        }
        after[left.size()]++;
        if(left.size()<=3) {
            std::cout<<"{\"seed\":[";
            for(size_t i=0;i<seed.size();++i)std::cout<<(i?",":"")<<seed[i];
            std::cout<<"],\"surviving\":[";
            for(size_t i=0;i<left.size();++i)std::cout<<(i?",":"")<<left[i];
            std::cout<<"],\"bare_compatible\":"<<n<<"}\n";
        }
    };
    int max=lit.size();
    Board ab,abc,abcd;
    for(int i=0;i<max;i++) for(int j=i+1;j<max;j++){
        if(std::abs(lit[i])==std::abs(lit[j]))continue;
        for(int k=0;k<5;k++)ab[k]=masks[i][k]&masks[j][k];
        for(int k=j+1;k<max;k++){
            if(std::abs(lit[j])==std::abs(lit[k]))continue;
            for(int s=0;s<5;s++)abc[s]=ab[s]&masks[k][s];
            if(!quad){test({lit[i],lit[j],lit[k]},abc);continue;}
            for(int l=k+1;l<max;l++){
                for(int s=0;s<5;s++)abcd[s]=abc[s]&masks[l][s];
                test({lit[i],lit[j],lit[k],lit[l]},abcd);
            }
        }
    }
    std::cerr<<"frontier "<<R.size()<<" source_viable_evaluated "<<scanned<<" original_bcp "<<source_unsat<<"\n";
    for(auto [n,c]:hist)if(n<=unsigned(cutoff))std::cerr<<"available_before "<<n<<" "<<c<<"\n";
    for(auto [n,c]:after)std::cerr<<"after_combined_original_bcp "<<n<<" "<<c<<"\n";
}
