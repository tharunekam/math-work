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
    int p;std::vector<int> residue;std::vector<std::vector<u64>> mask;
    Filter(int q,const std::vector<mpq_class>& xs):p(q),mask(p+1,std::vector<u64>((xs.size()+63)/64)){
        std::vector<int> inv(p);inv[1]=1;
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
void scan(int id,const std::vector<mpq_class>& xs){
    const int n=xs.size(),w=(n+63)/64;
    std::vector<std::vector<int>> adj(n);std::vector<Filter> filters;u64 survived=0,edges=0,near=0;
    for(int p:primes)filters.emplace_back(p,xs);
    for(int i=0;i<n;++i){
        std::array<const u64*,12> m;for(std::size_t j=0;j<filters.size();++j)m[j]=filters[j].mask[filters[j].residue[i]].data();
        for(int j=i/64;j<w;++j){
            u64 bits=m[0][j]&m[1][j]&m[2][j]&m[3][j]&m[4][j]&m[5][j]&m[6][j]&m[7][j]&m[8][j]&m[9][j]&m[10][j]&m[11][j];
            if(j==i/64)bits&=(~u64(0)<<(i%64));
            while(bits){
                int k=j*64+__builtin_ctzll(bits);bits&=bits-1;++survived;
                const mpz_class den=xs[i].get_den()*xs[k].get_den(),v=(den+xs[i].get_num()*xs[k].get_num())*den;
                if(v<0||!mpz_perfect_square_p(v.get_mpz_t()))continue;
                adj[i].push_back(k);if(k!=i)adj[k].push_back(i);++edges;
            }
        }
    }
    std::map<std::pair<int,int>,int> first;
    for(int i=0;i<n;++i)for(std::size_t j=0;j<adj[i].size();++j)for(std::size_t k=j+1;k<adj[i].size();++k){
        auto pair=std::minmax(adj[i][j],adj[i][k]);auto at=first.emplace(pair,i);
        if(!at.second){std::cout<<"witness "<<id<<" "<<pair.first<<" "<<pair.second<<" "<<at.first->second<<" "<<i<<std::endl;}
        else{++near;std::cout<<"rectangle "<<id<<" "<<pair.first<<" "<<pair.second<<" "<<i<<"\n";}
    }
    std::cout<<"group "<<id<<" "<<n<<" "<<survived<<" "<<edges<<" "<<near<<std::endl;
}
int main(){
    int id,j,last=-1;std::vector<mpq_class> xs;mpq_class value;
    while(std::cin>>id>>j>>value){
        if(id!=last){if(last>=0)scan(last,xs);xs.clear();last=id;}
        if(j!=int(xs.size()))return 3;xs.push_back(value);
    }
    if(last>=0)scan(last,xs);
}
