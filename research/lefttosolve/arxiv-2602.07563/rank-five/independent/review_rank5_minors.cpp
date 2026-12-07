// Direct Bareiss elimination of the entire Hurwitz matrix. Each pivot is
// a leading determinant; the comparison subtracts a positive error envelope.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
using Z = mpz_class;
int main() {
    unsigned d,w;
    Z D;
    if(!(std::cin>>d>>w>>D)||w%64||d!=10) return 2;
    const size_t stride=d*d+1, slots=stride*stride;
    auto readpoly=[&]() {
        Z result,c;
        for(size_t a=0;a<=d;++a)for(size_t b=0;b<=d;++b) {
            if(!(std::cin>>c)) std::exit(3);
            result+=c<<(w*(a+stride*b));
        }
        return result;
    };
    std::vector<Z> a(d+1);
    for(auto& v:a) v=readpoly();
    Z H=readpoly(), envelope=1, fact=1;
    // Center every output digit simultaneously. The degree and l1 bounds
    // imply 0 < c+B/2 < B for every signed coefficient, so this addition
    // yields ordinary unsigned digits without any serial carry handling.
    Z bias=0;
    for(size_t i=0;i<slots;++i)mpz_setbit(bias.get_mpz_t(),w*i+w-1);
    auto check=[&](unsigned j,const Z& p) {
        unsigned effective=std::max(j,1U);
        if(j) {envelope*=H;fact*=j;}
        Z deficit=D*p-effective*d*fact*(j?envelope:H);
        const size_t nword=w/64;
        std::vector<uint64_t> block(slots*nword);
        Z encoded=deficit+bias;
        if(encoded<=0 || mpz_sizeinbase(encoded.get_mpz_t(),2)>w*slots) std::exit(5);
        size_t written;
        mpz_export(block.data(),&written,-1,8,0,0,encoded.get_mpz_t());
        unsigned count=0,bad=0;
        for(size_t i=0;i<slots;++i) {
            const uint64_t center=uint64_t(1)<<63,top=block[(i+1)*nword-1];
            int sg=top<center?-1:top>center?1:0;
            if(!sg) for(size_t t=0;t+1<nword;++t) if(block[i*nword+t]) {sg=1;break;}
            size_t a=i%stride,b=i/stride;
            if(a>effective*d||b>effective*d) {
                if(sg!=0) std::exit(4);
            } else if(i || j) {
                ++count;
                if(sg<=0) ++bad;
            }
        }
        std::cout<<j<<" "<<count<<" "<<bad<<"\n"<<std::flush;
    };
    check(0,a[0]);
    std::vector<std::vector<Z>> M(d,std::vector<Z>(d));
    for(int i=0;i<int(d);++i)for(int j=0;j<int(d);++j){
        int at=1+2*j-i;
        if(0<=at && at<=int(d)) M[i][j]=a[at];
    }
    Z last=1;
    for(unsigned k=0;k<d;++k) {
        Z pivot=M[k][k];if(pivot==0)return 6;
        check(k+1,pivot);
        for(unsigned i=k+1;i<d;++i){
            for(unsigned j=k+1;j<d;++j) {
                Z t=M[i][j]*pivot-M[i][k]*M[k][j];
                if(!mpz_divisible_p(t.get_mpz_t(),last.get_mpz_t()))return 7;
                mpz_divexact(M[i][j].get_mpz_t(),t.get_mpz_t(),last.get_mpz_t());
            }
            M[i][k]=0;
        }
        last=std::move(pivot);
        std::vector<Z>().swap(M[k]);
    }
}
