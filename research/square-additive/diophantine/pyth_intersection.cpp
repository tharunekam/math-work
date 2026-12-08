// Exact multiplicative collisions inside finite intersections P and m^{-1}P.
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using u64=std::uint64_t;
constexpr u64 prime=(u64(1)<<61)-1;
u64 multiply(u64 a,u64 b){__uint128_t v=__uint128_t(a)*b;u64 r=u64(v&prime)+u64(v>>61);return r>=prime?r-prime:r;}
u64 powmod(u64 a,u64 e){u64 b=1;while(e){if(e&1)b=multiply(b,a);a=multiply(a,a);e>>=1;}return b;}
struct Val{u64 unit;int ord;};struct Pair{u64 code;int ord;unsigned i,j;};
Val value(const mpq_class&q){
    mpz_class n=q.get_num(),d=q.get_den();int v=0;
    while(mpz_divisible_ui_p(n.get_mpz_t(),prime)){n/=prime;++v;}
    while(mpz_divisible_ui_p(d.get_mpz_t(),prime)){d/=prime;--v;}
    return {multiply(mpz_fdiv_ui(n.get_mpz_t(),prime),powmod(mpz_fdiv_ui(d.get_mpz_t(),prime),prime-2)),v};
}
void solve(int id,const mpq_class& scale,const std::vector<mpq_class>& xs){
    const auto n=xs.size();std::vector<Val> ps; for(auto& x:xs)ps.push_back(value(x));
    std::vector<Pair> products;products.reserve(n*(n-1)/2);u64 repeated=0,nontrivial=0;
    Val bound=value(1/scale);
    for(unsigned i=1;i<n;++i)for(unsigned j=0;j<i;++j){
        u64 u=multiply(ps[i].unit,ps[j].unit);int v=ps[i].ord+ps[j].ord;
        if(u==bound.unit&&v==bound.ord&&xs[i]*xs[j]*scale==1)continue;
        products.push_back({u,v,i,j});
    }
    std::sort(products.begin(),products.end(),[](const Pair&a,const Pair&b){return a.ord!=b.ord?a.ord<b.ord:a.code<b.code;});
    for(std::size_t k=0;k<products.size();){
        std::size_t l=k+1;while(l<products.size()&&products[l].ord==products[k].ord&&products[l].code==products[k].code)++l;
        if(l-k>1)for(std::size_t i=k;i<l;++i)for(std::size_t j=k;j<i;++j){
            ++repeated;auto a=products[i],b=products[j];mpq_class z=xs[a.i]*xs[a.j];
            if(z!=xs[b.i]*xs[b.j])continue;
            ++nontrivial;
            mpq_class w=xs[a.i]/xs[a.j],v=xs[b.i]/xs[b.j],x=scale*scale*z;
            if(x==1||z==1)std::cout<<"near ";else std::cout<<"five ";
            std::cout<<id<<" "<<z<<" "<<x<<" "<<w<<" "<<v<<std::endl;
        }
        k=l;
    }
    std::cout<<"group "<<id<<" "<<n<<" "<<products.size()<<" "<<repeated<<" "<<nontrivial<<std::endl;
}
int main(){
    int id,n;mpq_class m,x;while(std::cin>>id>>m>>n){if(n<2||m<=0||m==1)return 2;
        std::vector<mpq_class> xs(n);for(auto& a:xs)if(!(std::cin>>a)||a<=0||a==1)return 3;
        solve(id,m,xs);
    }
}
