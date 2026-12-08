// Compute a rational square-sum incidence matrix with conservative modular exclusions.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Word=std::uint64_t;
struct Entry{mpq_class q;mpz_class uv,vv;};
struct Sieve{
    int p;
    std::vector<int> inverse;
    std::vector<std::vector<Word>> masks;
    int residue(const Entry& r)const{
        int v=mpz_fdiv_ui(r.q.get_den_mpz_t(),p);
        return v?mpz_fdiv_ui(r.q.get_num_mpz_t(),p)*inverse[v]%p:p;
    }
    Sieve(int p,const std::vector<Entry>& columns,int words):p(p),inverse(p),masks(p+1,std::vector<Word>(words)){
        inverse[1]=1;
        for(int i=2;i<p;++i)inverse[i]=p-(p/i)*inverse[p%i]%p;
        std::vector<bool> sq(p);
        for(int h=0;h<p;++h)sq[h*h%p]=true;
        for(int j=0;j<int(columns.size());++j){
            int a=residue(columns[j]);
            for(int r=0;r<=p;++r)if(r==p||a==p||sq[(r+a)%p])masks[r][j/64]|=Word(1)<<(j%64);
        }
    }
};
int main(){
    int m,n;if(!(std::cin>>m>>n)||m<0||n<0)return 2;
    std::vector<Entry> rows(m),cols(n);
    for(auto* list:{&rows,&cols})for(auto& e:*list){
        if(!(std::cin>>e.q))return 3;
        e.uv=e.q.get_num()*e.q.get_den();e.vv=e.q.get_den()*e.q.get_den();
    }
    int words=(n+63)/64;std::vector<Sieve> f;
    for(int p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67})f.emplace_back(p,cols,words);
    for(auto& r:rows){
        std::vector<Word> bits(words,~Word(0));
        for(auto& s:f){
            const auto& mask=s.masks[s.residue(r)];
            for(int j=0;j<words;++j)bits[j]&=mask[j];
        }
        mpz_class hits=0,value;
        for(int k=0;k<words;++k){
            Word w=bits[k];
            while(w){
                int j=k*64+__builtin_ctzll(w);w&=w-1;
                value=r.uv*cols[j].vv+cols[j].uv*r.vv;
                if(value>=0&&mpz_perfect_square_p(value.get_mpz_t()))mpz_setbit(hits.get_mpz_t(),j);
            }
        }
        std::cout<<hits.get_str(16)<<'\n';
    }
}
