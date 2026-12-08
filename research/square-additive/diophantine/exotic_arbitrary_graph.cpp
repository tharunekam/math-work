// Exact D(1) extras graph. Self-edges count and the two sides may share a vertex.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using u64=std::uint64_t;
constexpr std::array<int,12> primes={71,73,79,83,89,97,101,103,107,109,113,127};
struct Filter{
    int p;std::vector<int> residue,inv;std::vector<std::vector<u64>> mask;
    Filter(int q,const std::vector<mpq_class>& xs):p(q),mask(p+1,std::vector<u64>((xs.size()+63)/64)){
        inv.assign(p,0);inv[1]=1;
        for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;
        std::vector<bool> qr(p);for(int i=0;i<p;++i)qr[i*i%p]=true;
        for(std::size_t i=0;i<xs.size();++i){
            const int den=mpz_fdiv_ui(xs[i].get_den_mpz_t(),p);
            int v=den?mpz_fdiv_ui(xs[i].get_num_mpz_t(),p)*inv[den]%p:p;
            residue.push_back(v);
            const u64 bit=u64(1)<<(i%64);
            for(int r=0;r<p;++r)if(v==p||qr[(1+r*v)%p])mask[r][i/64]|=bit;
            mask[p][i/64]|=bit;
        }
    }
};
void scan(int id,const std::vector<mpq_class>& left,const std::vector<mpq_class>& right){
    const int n=left.size(),w=(n+63)/64;
    std::vector<Filter> fs;u64 tested=0,edges=0,two=0;
    for(int p:primes)fs.emplace_back(p,left);
    for(std::size_t j=0;j<right.size();++j){
        std::array<const u64*,12> m;
        for(std::size_t k=0;k<fs.size();++k){
            auto& f=fs[k];int d=mpz_fdiv_ui(right[j].get_den_mpz_t(),f.p);
            int r=d?mpz_fdiv_ui(right[j].get_num_mpz_t(),f.p)*f.inv[d]%f.p:f.p;
            m[k]=f.mask[r].data();
        }
        std::vector<int> hits;
        for(int k=0;k<w;++k){
            u64 bits=m[0][k]&m[1][k]&m[2][k]&m[3][k]&m[4][k]&m[5][k]&m[6][k]&m[7][k]&m[8][k]&m[9][k]&m[10][k]&m[11][k];
            while(bits){
                int t=64*k+__builtin_ctzll(bits);bits&=bits-1;++tested;
                const mpz_class den=right[j].get_den()*left[t].get_den(),v=(den+right[j].get_num()*left[t].get_num())*den;
                if(v>=0&&mpz_perfect_square_p(v.get_mpz_t())){hits.push_back(t);++edges;}
            }
        }
        if(hits.size()>=2){++two;std::cout<<"common "<<id<<" "<<j;for(int t:hits)std::cout<<" "<<t;std::cout<<"\n";}
    }
    std::cout<<"group "<<id<<" "<<n<<" "<<right.size()<<" "<<tested<<" "<<edges<<" "<<two<<std::endl;
}
int main(){
    int id,j,last=-1;char side;std::vector<mpq_class> L,R;mpq_class value;
    while(std::cin>>id>>side>>j>>value){
        if(id!=last){if(last>=0)scan(last,L,R);L.clear();R.clear();last=id;}
        auto& arr=side=='L'?L:R;
        if(j!=int(arr.size())||(side!='L'&&side!='R'))return 3;
        arr.push_back(value);
    }
    if(last>=0)scan(last,L,R);
}
