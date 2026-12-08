// Intersect exact finite-field necessary conditions in a four-parameter multiplicative conic family.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Word=std::uint64_t;
bool prime(int p){for(int x=2;x<=p/x;++x)if(p%x==0)return false;return p>=2;}
struct Field{
    int p;std::vector<int> inv,head,first,second;std::vector<Word> mask;
    explicit Field(int modulus):p(modulus),inv(p),mask(p){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-(p/i)*inv[p%i]%p;}
    int value(mpq_class t){
        int d=mpz_fdiv_ui(t.get_den_mpz_t(),p);
        return d?mpz_fdiv_ui(t.get_num_mpz_t(),p)*inv[d]%p:-1;
    }
    std::vector<int> powers(int x,int lo,int hi){
        int v=1;for(int i=0;i<-lo;++i)v=v*inv[x]%p;
        std::vector<int> t;for(int i=lo;i<=hi;++i){t.push_back(v);v=v*x%p;}
        return t;
    }
    bool prepare(const std::array<mpq_class,9>&data,int bound,int depth){
        std::array<int,9>x;for(int i=0;i<9;++i){x[i]=value(data[i]);if(x[i]<0)return false;}
        if(!x[0]||!x[4]||!x[5]||!x[6]||!x[7]||!x[8])return false;
        std::vector<bool> sq(p),good(p);
        for(int y=0;y<p;++y)sq[y*y%p]=true;
        for(int t=1;t<p;++t){
            int leg=(p+t-x[0]*inv[t]%p)%p*inv[2]%p;int z=leg*leg%p;
            good[t]=sq[(z+x[1])%p]&&sq[(z+x[2])%p]&&sq[(z+x[3])%p];
        }
        head=powers(x[4]*x[4]%p*inv[x[0]]%p,0,depth);for(auto&h:head)h=h*x[4]%p*x[8]%p;
        first=powers(x[5]*inv[x[4]]%p,-bound,bound);
        second=powers(x[6]*inv[x[4]]%p,-bound,bound);
        auto third=powers(x[7]*inv[x[4]]%p,-bound,bound);
        for(int a=1;a<p;++a)for(unsigned k=0;k<third.size();++k)if(good[a*third[k]%p])mask[a]|=Word(1)<<k;
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=4&&argc!=6&&argc!=7)return 2;
    const bool drift=argc==7;
    if(drift&&std::string(argv[6])!="--drift")return 2;
    int bound=std::stoi(argv[1]),depth=std::stoi(argv[2]),np=std::stoi(argv[3]);
    int skip=argc>=6?std::stoi(argv[4]):-1,skip_depth=argc>=6?std::stoi(argv[5]):-1;
    if(bound<1||bound>31||depth<0||np<1||np>80||skip>bound||skip_depth>depth)return 2;
    int id;std::array<mpq_class,9> z;
    while(std::cin>>id){
        for(int i=0;i<(drift?9:8);++i)if(!(std::cin>>z[i]))return 3;
        if(!drift)z[8]=1;
        std::vector<Field> fs;for(int p=11;int(fs.size())<np;++p)if(prime(p)){Field f(p);if(f.prepare(z,bound,depth))fs.push_back(std::move(f));}
        int n=0;
        for(int h=0;h<=depth;++h)for(int i=0;i<=2*bound;++i)for(int j=0;j<=2*bound;++j){
            Word mask=~Word(0);
            for(auto& f:fs){
                int v=f.head[h]*f.first[i]%f.p*f.second[j]%f.p;
                mask&=f.mask[v];if(!mask)break;
            }
            while(mask){int k=__builtin_ctzll(mask);mask&=mask-1;
                if(h<=skip_depth&&std::abs(i-bound)<=skip&&std::abs(j-bound)<=skip&&std::abs(k-bound)<=skip)continue;
                ++n;std::cout<<"hit "<<id<<' '<<h<<' '<<i-bound<<' '<<j-bound<<' '<<k-bound<<'\n';}
        }
        std::cout<<"case "<<id<<' '<<n<<'\n';
    }
}
