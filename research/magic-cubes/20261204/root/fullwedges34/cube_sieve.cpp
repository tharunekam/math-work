#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

constexpr std::array<unsigned,22> primes{7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211};

struct Vertex {
    mpz_class numerator, denominator;
    std::array<uint8_t, primes.size()> cubes;
    std::vector<unsigned> neighbors;
};

int main(int argc, char **argv) {
    if (argc<2 || argc>4) throw std::runtime_error("expected graph file and scan flags");
    bool all_exact=false, path3=false;
    for (int k=2;k<argc;++k) {
        const std::string flag(argv[k]);
        if (flag=="--exact-all") all_exact=true;
        else if (flag=="--three-edge") path3=true;
        else throw std::runtime_error("unknown scan flag");
    }
    std::ifstream input(argv[1]);
    size_t nv,ne;
    if (!(input >> nv >> ne)) throw std::runtime_error("graph header");
    std::array<std::vector<uint8_t>, primes.size()> residues,inverses;
    for (size_t k=0; k<primes.size(); ++k) {
        auto p=primes[k];
        residues[k].assign(p,0);
        inverses[k].assign(p,0);
        for (unsigned i=0; i<p; ++i) {
            residues[k][i*i*i%p]=1;
            for (unsigned j=1; j<p; ++j) if ((i*j)%p==1) inverses[k][i]=j;
        }
    }
    std::vector<Vertex> vs(nv);
    for (auto &v: vs) {
        if (!(input >> v.numerator >> v.denominator) || v.numerator<=0 || v.denominator<=0)
            throw std::runtime_error("invalid ratio");
        for (size_t k=0;k<primes.size();++k) {
            auto p=primes[k], n=unsigned(mpz_fdiv_ui(v.numerator.get_mpz_t(),p));
            auto d=unsigned(mpz_fdiv_ui(v.denominator.get_mpz_t(),p));
            auto x=n*inverses[k][d]%p;
            v.cubes[k]=d ? x*x*x%p : 255;
        }
        if (all_exact) {
            mpz_pow_ui(v.numerator.get_mpz_t(),v.numerator.get_mpz_t(),3);
            mpz_pow_ui(v.denominator.get_mpz_t(),v.denominator.get_mpz_t(),3);
        }
    }
    for (size_t e=0;e<ne;++e) {
        unsigned a,b;
        if (!(input>>a>>b) || a>=b || b>=nv) throw std::runtime_error("edge");
        vs[a].neighbors.push_back(b);
        vs[b].neighbors.push_back(a);
    }
    std::vector<size_t> deg(nv);
    std::vector<unsigned> leaves;
    for (size_t i=0; i<nv; ++i) {
        deg[i]=vs[i].neighbors.size();
        if (deg[i]==1) leaves.push_back(i);
    }
    for (size_t i=0; i<leaves.size(); ++i) {
        auto v=leaves[i];
        if (deg[v]!=1) continue;
        deg[v]=0;
        for (auto w:vs[v].neighbors)
            if (deg[w] && --deg[w]==1) leaves.push_back(w);
    }
    size_t core=0;
    for (auto d:deg) core+=(d>0);
    std::vector<std::vector<unsigned>> closures;
    std::array<size_t,primes.size()> rejections{};
    size_t count=0,exact=0,nonpositive=0;
    mpz_class n,root;
    auto test=[&](unsigned left,unsigned left_middle,unsigned right_middle,unsigned right) {
            const auto &u=vs[left],&v=vs[right];
            ++count;
            bool reject=false;
            for (size_t k=0;!all_exact && k<primes.size();++k) {
                auto a=u.cubes[k],b=v.cubes[k];
                if (a==255 || b==255) continue;
                auto p=primes[k];
                auto r=(unsigned(a)+b+p-1)%p;
                if (!residues[k][r]) {++rejections[k];reject=true;break;}
            }
            if (reject) return;
            ++exact;
            if (all_exact) {
                n=u.numerator*v.denominator + v.numerator*u.denominator - u.denominator*v.denominator;
            } else {
                mpz_class x=u.numerator*v.denominator,y=v.numerator*u.denominator,z=u.denominator*v.denominator;
                n=x*x*x+y*y*y-z*z*z;
            }
            if (n<=0) {++nonpositive;return;}
            if (mpz_root(root.get_mpz_t(),n.get_mpz_t(),3)) {
                if (path3) closures.push_back({left,left_middle,right_middle,right});
                else closures.push_back({left_middle,left,right});
            }
    };
    for (unsigned x=0;x<nv;++x) {
        const auto &nb=vs[x].neighbors;
        if (path3) {
            for (auto y:nb) {
                if (x>=y || vs[y].neighbors.size()<2 || nb.size()<2) continue;
                for (auto l:nb) if (l!=y)
                    for (auto r:vs[y].neighbors) if (r!=x && r!=l) test(l,x,y,r);
            }
        } else {
            for (size_t i=0;i<nb.size();++i)
                for (size_t j=i+1;j<nb.size();++j) test(nb[i],x,x,nb[j]);
        }
    }
    std::cout<<(path3?"{\"three_edge_paths\":":"{\"wedges\":")<<count<<",\"core_vertices\":"<<core<<",\"modular_rejections_by_prime\":{";
    for (size_t k=0;k<primes.size();++k)
        std::cout<<(k?",":"")<<"\""<<primes[k]<<"\":"<<rejections[k];
    std::cout<<"},\"exact_survivors\":"<<exact<<",\"nonpositive_survivors\":"<<nonpositive
             <<",\"positive_cube_closures\":[";
    for (size_t k=0;k<closures.size();++k) {
        const auto &a=closures[k];
        std::cout<<(k?",":"")<<"[";
        for (size_t i=0;i<a.size();++i) {
            mpz_class num=vs[a[i]].numerator,den=vs[a[i]].denominator;
            if (all_exact) {
                mpz_root(num.get_mpz_t(),num.get_mpz_t(),3);
                mpz_root(den.get_mpz_t(),den.get_mpz_t(),3);
            }
            std::cout<<(i?",":"")<<"\""<<num<<"/"<<den<<"\"";
        }
        std::cout<<"]";
    }
    std::cout<<"]}\n";
}
