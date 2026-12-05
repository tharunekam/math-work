#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// e[k] is the k-th elementary symmetric function of the chosen powers of two.
using Int = mpz_class;
using Terms = std::vector<Int>;
void insert(Terms &e, unsigned exponent) {
    e.emplace_back(0);
    for (std::size_t k=e.size()-1;k>0;--k) e[k]+=e[k-1]<<exponent;
}
Int moment(const Terms &e,unsigned shape) {
    Int total=0, factor=1;
    for (unsigned k=0;k<e.size();++k) {
        total+=factor*e[k];
        factor*=shape+k;
    }
    return total;
}
bool decode(const Int &rhs, std::vector<unsigned> &indices) {
    Int residual=rhs-1;
    Terms e{1};
    while (residual>0) {
        unsigned k=mpz_scan1(residual.get_mpz_t(),0);
        if (!k) throw std::logic_error("residual not even");
        if (!indices.empty() && k<=indices.back()+1) throw std::logic_error("digit order");
        indices.push_back(k-1);
        residual-=moment(e,2)<<k;
        if (residual<0) return false;
        insert(e,k);
    }
    if (moment(e,1)!=rhs) throw std::logic_error("bad witness");
    return true;
}
std::uint64_t checked=0, any=0, eligible=0;
void visit(unsigned start,unsigned end,unsigned maxcard,bool adjacent,
           const Terms &e,std::vector<unsigned> &t) {
    if (t.size()%2==1 && adjacent) {
        ++checked;
        Int y=moment(e,3);std::vector<unsigned> s;
        if (decode(y,s)) {
            ++any;
            if (s.size()%2) {
                ++eligible;
                std::cout<<"COLLISION "<<y<<" s";for(auto j:s)std::cout<<" "<<j;
                std::cout<<" t";for(auto j:t)std::cout<<" "<<j;std::cout<<std::endl;
            }
        }
    }
    if (t.size()>=maxcard) return;
    for (unsigned j=start;j<end;++j) {
        Terms next=e;insert(next,j+1);
        bool a=adjacent||(!t.empty()&&j==t.back()+1);
        t.push_back(j);visit(j+1,end,maxcard,a,next,t);t.pop_back();
    }
}

// For fixed offsets, check every possible translate allowed by the leading-factor bound.
void all_translates(unsigned width) {
    if (width>26 || width<3) throw std::logic_error("unsupported shift-pattern width");
    std::uint64_t shapes=0;
    unsigned largest=0;
    for (std::uint64_t mask=1;mask<(std::uint64_t(1)<<width);mask+=2) {
        unsigned m=__builtin_popcountll(mask);
        if (!(m%2) || !(mask & (mask>>1))) continue;
        ++shapes;
        std::vector<unsigned> t;unsigned sum=0;
        for(unsigned i=0;i<width;++i)if(mask>>i&1){t.push_back(i);sum+=i;}
        Int factorial;
        mpz_fac_ui(factorial.get_mpz_t(),m+2);
        factorial/=2;
        Int growth=Int(m+2)<<sum, bound=std::max(factorial,growth);
        unsigned last=mpz_sizeinbase(bound.get_mpz_t(),2)-1;
        largest=std::max(largest,last);
        for(unsigned minimum=1;minimum<=last;++minimum) {
            Terms e{1};for(auto i:t)insert(e,minimum+i);
            Int y=moment(e,3);std::vector<unsigned> s;++checked;
            if (decode(y,s)) {
                ++any;
                if(s.size()%2) {
                    ++eligible;
                    std::cout<<"COLLISION "<<y<<" s";for(auto j:s)std::cout<<" "<<j;
                    std::cout<<" t";for(auto j:t)std::cout<<" "<<minimum-1+j;
                    std::cout<<std::endl;
                }
            }
        }
    }
    std::cout<<"{\"shape_width\":"<<width<<",\"patterns\":"<<shapes<<",\"tested_translates\":"<<checked
             <<",\"largest_min_weight_exponent\":"<<largest<<",\"any_finite_S_in_range\":"<<any<<",\"odd_S\":"<<eligible<<"}"<<std::endl;
}

int main(int argc,char **argv) {
    if(argc!=3)return 1;
    if(std::string(argv[1])=="shapes"){all_translates(std::stoul(argv[2]));return 0;}
    unsigned width=std::stoul(argv[1]),card=std::stoul(argv[2]);
    // Check the decoder on every subset of nine indices, including the empty set.
    for(unsigned mask=0;mask<512;++mask) {
        Terms e{1};std::vector<unsigned> s,d;
        for(unsigned i=0;i<9;++i)if(mask>>i&1){s.push_back(i);insert(e,i+1);}
        if(!decode(moment(e,1),d)||d!=s)throw std::logic_error("round trip");
    }
    std::vector<unsigned> t;visit(0,width,card,false,Terms{1},t);
    std::cout<<"{\"width\":"<<width<<",\"maxcard\":"<<card<<",\"tested\":"<<checked
             <<",\"any_finite_S\":"<<any<<",\"odd_S\":"<<eligible<<"}"<<std::endl;
}
