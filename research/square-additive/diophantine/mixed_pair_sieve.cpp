// Finite-field sieve for two different additional points and one marked translate.
#include "mw_finite.hpp"
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>

struct RationalPoint { mpq_class x,y; };
struct Proposal { int i,j,m,n,k,mask; };

struct RationalMod {
    int p;
    std::vector<int> inv;
    explicit RationalMod(int p):p(p),inv(p){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-(p/i)*inv[p%i]%p;}
    int operator()(const mpq_class& x)const{
        int den=mpz_fdiv_ui(x.get_den_mpz_t(),p);
        if(!den)return -1;
        return mpz_fdiv_ui(x.get_num_mpz_t(),p)*inv[den]%p;
    }
};

int main(int argc,char**argv){
    if(argc!=2)return 2;
    const int prime_count=std::stoi(argv[1]);
    if(prime_count<1||prime_count>150)return 2;
    int id,count;
    mpq_class l,r,a,b;
    while(std::cin>>id>>l>>r>>a>>b>>count){
        if(count<4||count>2000)return 3;
        std::vector<RationalPoint> points(count);
        for(auto& v:points)if(!(std::cin>>v.x>>v.y))return 4;
        std::vector<Proposal> trials;
        std::vector<int> sizes,primes;
        const U64 vectors=static_cast<U64>(count-4)*(count-5)/2*8*9;
        for(int p=11;int(primes.size())<prime_count;++p){
            if(!prime(p))continue;
            RationalMod reduce(p);
            const int x=reduce(l),y=reduce(r),left=reduce(a),right=reduce(b);
            if(x<=0||y<=0||x==y||left<0||right<0)continue;
            Curve curve(p);curve.set(x,y);
            std::vector<bool> squares(p);
            for(int j=0;j<p;++j)squares[j*j%p]=true;
            std::vector<int> pass(p);
            for(int j=0;j<p;++j){
                auto ok=[&](int t){return squares[t]&&squares[(t+x)%p]&&squares[(t+y)%p]&&squares[(t+left)%p]&&squares[(t+right)%p];};
                if(ok(j))pass[j]|=1;
                if(!j||ok((x*y%p)*reduce.inv[j]%p))pass[j]|=2;
            }
            std::vector<std::array<Point,5>> mul;
            for(auto v:points){
                int rx=reduce(v.x),ry=reduce(v.y);
                if((rx<0)!=(ry<0))return 5;
                Point pt=rx<0?infinity:Point{rx,ry};
                if(rx>=0&&ry*ry%p!=rx*(rx+x)%p*(rx+y)%p)return 6;
                auto twice=curve.add(pt,pt);
                mul.push_back({curve.neg(twice),curve.neg(pt),infinity,pt,twice});
            }
            std::vector<Point> shifts{infinity};
            for(int i=0;i<4;++i){shifts.push_back(mul[i][3]);shifts.push_back(mul[i][1]);}
            auto mask=[&](Point pt){return pt.x<0?3:pass[pt.x];};
            if(primes.empty()){
                for(int i=4;i<count;++i)for(int j=4;j<i;++j)
                    for(int m:{1,2})for(int n:{-2,-1,1,2}){
                        Point base=curve.add(mul[i][m+2],mul[j][n+2]);
                        for(int k=0;k<int(shifts.size());++k){
                            int z=mask(curve.add(base,shifts[k]));
                            if(z)trials.push_back({i,j,m,n,k,z});
                        }
                    }
            }else{
                auto end=std::remove_if(trials.begin(),trials.end(),[&](Proposal& c){
                    auto base=curve.add(mul[c.i][c.m+2],mul[c.j][c.n+2]);
                    c.mask&=mask(curve.add(base,shifts[c.k]));
                    return c.mask==0;
                });
                trials.erase(end,trials.end());
            }
            primes.push_back(p);sizes.push_back(trials.size());
        }
        for(auto c:trials)std::cout<<"hit "<<id<<' '<<c.i<<' '<<c.j<<' '<<c.m<<' '<<c.n<<' '<<c.k<<' '<<c.mask<<'\n';
        std::cout<<"curve "<<id<<' '<<vectors;
        for(unsigned j=0;j<primes.size();++j)std::cout<<' '<<primes[j]<<' '<<sizes[j];
        std::cout<<'\n';
    }
}
