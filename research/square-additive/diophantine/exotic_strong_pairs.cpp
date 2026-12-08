// Find common-squareclass rational strong D(1) pairs by grouping primitive Pythagorean directions.
#include "asymmetric_graph.hpp"
#include <unordered_map>
struct Rat {u64 a,b;};
u64 sf_times(u64 a,u64 b){u64 g=std::gcd(a,b);return a/g*(b/g);}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    const int H=std::stoi(argv[1]);if(H<2||H>8000)return 3;
    std::vector<u64> sf(2*H+1,1);
    for(int p=2;p<=2*H;++p)if(sf[p]==1){
        // p can be a square with sf=1; rule out composites using trial division.
        bool prime=true;for(int t=2;t<=p/t;++t)if(p%t==0){prime=false;break;}
        if(!prime)continue;
        for(int j=p;j<=2*H;j+=p){int k=j;bool odd=false;while(k%p==0){k/=p;odd=!odd;}if(odd)sf[j]*=p;}
    }
    std::unordered_map<u64,std::vector<Rat>> families;
    u64 candidates=0,found=0,directions=0;
    for(int m=2;m<=H;++m)for(int n=1+(m%2);n<m;n+=2)if(std::gcd(m,n)==1){
        const u64 a=u64(m-n)*(m+n),b=2ULL*m*n;
        u64 D=sf_times(sf_times(sf_times(sf_times(2,sf[m]),sf[n]),sf[m-n]),sf[m+n]);
        auto& f=families[D];f.push_back({a,b});f.push_back({b,a});directions+=2;
    }
    for(const auto& [D,f]:families)for(std::size_t i=0;i<f.size();++i)for(std::size_t j=0;j<i;++j){
        const u64 num=f[i].a*f[j].a,den=f[i].b*f[j].b;
        if(num>=den)continue;
        ++candidates;
        if(!square(i128(num+den)*den))continue;
        ++found;std::cout<<"pair "<<D<<" "<<f[i].a<<" "<<f[i].b<<" "<<f[j].a<<" "<<f[j].b<<"\n";
    }
    std::cout<<"summary "<<H<<" "<<directions<<" "<<families.size()<<" "<<candidates<<" "<<found<<std::endl;
}
