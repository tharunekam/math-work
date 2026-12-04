#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using i64=std::int64_t;
using wide=__int128_t;
struct V{int p,q;i64 A,B,C;};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    const int high=std::atoi(argv[1]),den=std::atoi(argv[2]);
    if(high<2||high>2000||den<1||den>40)return 1;
    std::vector<V> R;
    for(int d=1;d<=den;d++)for(int n=-high;n<=high;n++){
        if(std::gcd(std::abs(n),d)!=1||n*n<=2*d*d)continue;
        R.push_back({n,d,i64(n-d)*(n-d),i64(d)*d,i64(n)*n-2LL*d*d});
    }
    i64 triples=0,positive=0,one=0,two=0,three=0;
    for(std::size_t i=0;i<R.size();i++)for(std::size_t j=0;j<i;j++){
        const auto p=R[i],q=R[j];
        const wide H=wide(p.A)*q.C+wide(q.A)*p.C-wide(p.C)*q.C;
        const wide G=wide(p.B)*q.C+wide(q.B)*p.C;
        const wide D=wide(p.C)*q.C;
        for(std::size_t k=0;k<j;k++){
            const auto r=R[k];
            ++triples;
            const wide U=H*r.C+D*r.A,V0=G*r.C+D*r.B;
            if(U<=0)continue;
            ++positive;
            const std::array<V,3>K{p,q,r};
            int count=0;
            for(const auto &z:K) {
                const wide l=wide(z.A)*V0-wide(z.B)*U;
                if(!l||l>=wide(z.C)*V0||l>=wide(z.C)*U)break;
                const wide num=2*U*z.C;
                if(num%l)break;
                ++count;
            }
            one+=count>=1;two+=count>=2;three+=count>=3;
            if(count==3)std::cout<<p.p<<' '<<p.q<<' '<<q.p<<' '<<q.q<<' '<<r.p<<' '<<r.q<<'\n';
        }
    }
    std::cerr<<"values "<<R.size()<<" triples "<<triples<<" positiveT "<<positive
             <<" first "<<one<<" second "<<two<<" allThree "<<three<<'\n';
}
