#include <gmpxx.h>
#include <cmath>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)==8);
struct Screen {
    U m; std::vector<bool> mask;
    Screen(U m,U a,U b,U c):m(m),mask(m) {
        std::vector<bool> qr(m);
        for(U i=0;i<m;++i) qr[i*i%m]=true;
        a%=m;b%=m;c%=m;
        for(U x=0;x<m;++x)mask[x]=qr[(((a*x+1)%m)*((b*x+1)%m)%m)*((c*x+1)%m)%m];
    }
};
U floor_sqrt(U n) {
    U x=static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while(x && x>n/x) --x;
    while(x+1<=n/(x+1))++x;
    return x;
}
int main() {
    U a,b,c,limit,count;
    while(std::cin>>a>>b>>c>>limit>>count){
        if(a==0 || a>1000000 || limit>((1UL<<63)-2)/a)
            throw std::runtime_error("parameters exceed native bounds");
        std::set<Z> known,inside;
        while(count--){Z x;std::cin>>x;known.insert(x);}
        std::vector<std::vector<U>> roots(a);
        for(U r=0;r<a;++r)roots[r*r%a].push_back(r);
        std::vector<Screen> screens;
        for(U m: {4032,715,323,667,1147,1763})screens.emplace_back(m,a,b,c);
        U nd,considered=0,exact=0;
        std::cin>>nd;
        for(U i=0;i<nd;++i){
            U d;std::cin>>d;
            Z modulus(a),dz(d),inv(0);
            if(a>1&&!mpz_invert(inv.get_mpz_t(),dz.get_mpz_t(),modulus.get_mpz_t()))throw std::runtime_error("uncoprime kernel");
            U vmax=floor_sqrt((a*limit+1)/d);
            for(U r:roots[inv.get_ui()])for(U v=(r==0?a:r);v<=vmax;v+=a){
                const U x=(d*v*v-1)/a;
                if(!x)continue;
                ++considered;
                bool pass=true;
                for(const Screen&s:screens)if(!s.mask[x%s.m]){pass=false;break;}
                if(!pass)continue;
                ++exact;
                Z zz(x),prod=(a*zz+1)*(b*zz+1)*(c*zz+1);
                if(mpz_perfect_square_p(prod.get_mpz_t()))inside.insert(zz);
            }
        }
        for(const auto& x:known)if(x<=limit&&!inside.contains(x))throw std::runtime_error("missed baseline witness");
        inside.insert(known.begin(),known.end());
        std::cout<<a<<" "<<limit<<" "<<considered<<" "<<exact<<" "<<inside.size();
        for(const auto&x:inside) std::cout<<" "<<x;
        std::cout<<"\n";
    }
}
