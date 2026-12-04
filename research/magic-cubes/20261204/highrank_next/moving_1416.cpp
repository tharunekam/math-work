// The guaranteed six entries are the 1st, 4th and 16th Fermat multiples.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Bits=std::uint64_t;
struct Point { int x=-1,y=0; };
struct Level {
    int p,words;
    std::vector<int> inv,is_cube;
    std::vector<Bits> masks;
    int mod(long long a)const{auto r=a%p;return int(r<0?r+p:r);}
    int cube(int x)const{return mod(1LL*x*x*x);}
    Point negate(Point q)const{return {q.x,mod(-q.y)};}
    Point add(Point a,Point b)const{
        if(a.x<0)return b;
        if(b.x<0)return a;
        if(a.x==b.x && mod(a.y+b.y)==0)return {};
        int m=a.x==b.x?mod(3LL*a.x*a.x*inv[mod(2*a.y)]):
                         mod(1LL*(b.y-a.y)*inv[mod(b.x-a.x)]);
        int x=mod(m*m-a.x-b.x);
        return {x,mod(m*(a.x-x)-a.y)};
    }
    std::vector<Point> multiples(Point q,int R)const{
        std::vector<Point> r(2*R+1);
        for(int n=1;n<=R;++n){r[R+n]=add(r[R+n-1],q);r[R-n]=negate(r[R+n]);}
        return r;
    }
    // Exact rational Fermat doubling in (upper,lower) coordinates.
    bool twice(int& U,int& L)const{
        int a=cube(U),b=cube(L),den=mod(a+b);
        if(!den)return false;
        int old=U;
        U=mod(1LL*L*mod(2*a-b)*inv[den]);
        L=mod(1LL*old*mod(2*b-a)*inv[den]);
        return true;
    }
    bool curve_points(int t,Point& P,Point& Q1,Point& Q2,int& D)const{
        if(!t)return false;
        std::array<int,3> U{t},L{1};
        int upper=t,lower=1;
        for(int i=1;i<=4;++i){
            if(!twice(upper,lower))return false;
            if(i==2||i==4){U[i/2]=upper;L[i/2]=lower;}
        }
        if(!U[0]||!L[0]) return false;
        int den=mod(cube(L[2])-cube(L[1]));
        if(!den) return false;
        int v=mod(1LL*(cube(L[2])-cube(L[0]))*inv[den]);
        D=mod(v*(1-v));if(!D)return false;
        auto get=[&](int x,int y){
            int b=mod(v*cube(x));
            int X=mod(-4LL*D*x*y),Y=mod(4LL*D*(2*b-1));
            return Point{X,Y};
        };
        P=get(1,1);
        Q1=get(mod(1LL*L[1]*inv[L[0]]),mod(1LL*L[2]*inv[L[0]]));
        Q2=get(mod(1LL*U[1]*inv[U[0]]),mod(1LL*U[2]*inv[U[0]]));
        if(P.y==Q1.y)return false;
        for(auto q:{P,Q1,Q2})
            if(mod(1LL*q.y*q.y-cube(q.x)-16LL*D*D))throw std::runtime_error("bad weighted root");
        return true;
    }
    Level(int prime,int radius,const std::vector<std::array<int,3>>& indices)
        :p(prime),words((indices.size()+63)/64),inv(p),is_cube(p),masks((p+1)*words,~Bits(0)){
        inv[1]=1;for(int j=2;j<p;++j)inv[j]=mod(-1LL*(p/j)*inv[p%j]);
        for(int j=0;j<p;++j)is_cube[cube(j)]=1;
        for(int t=0;t<p;++t){
            Point P,Q1,Q2;int D;
            if(!curve_points(t,P,Q1,Q2,D))continue;
            auto L=add(Q1,negate(P)),M=add(Q2,negate(P)),N=add(add(P,P),P);
            auto left=multiples(L,radius),mid=multiples(M,radius),right=multiples(N,radius);
            for(auto& q:left) q=add(P,q);
            std::vector<Point> pair;
            for(auto a:left)for(auto b:mid)pair.push_back(add(a,b));
            int d=inv[mod(Q1.y-P.y)],w=2*radius+1;
            Bits* out=masks.data()+t*words;
            std::fill(out,out+words,0);
            for(unsigned i=0;i<indices.size();++i){
                auto id=indices[i];
                Point q=add(pair[(id[0]+radius)*w+id[1]+radius],right[id[2]+radius]);
                if(q.x<0?is_cube[d]:is_cube[mod(1LL*(q.y-P.y)*d)])
                    out[i/64] |= Bits(1)<<(i%64);
            }
        }
    }
};
bool prime(int p){for(int i=2;i*i<=p;++i)if(p%i==0)return false;return true;}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int H=std::atoi(argv[1]),R=std::atoi(argv[2]),nprimes=std::atoi(argv[3]);
    if(H<2||R<1||R>6||nprimes<1||nprimes>100)return 2;
    std::vector<std::array<int,3>> indices;
    for(int a=-R;a<=R;++a)for(int b=-R;b<=R;++b)for(int c=-R;c<=R;++c)
        if(c||!((a==0&&b==0)||(a==1&&b==0)||(a==0&&b==1)))indices.push_back({a,b,c});
    std::vector<Level> tests;
    for(int p=139;int(tests.size())<nprimes;p+=6)if(prime(p))tests.emplace_back(p,R,indices);
    int words=tests[0].words;
    std::vector<Bits> bits(words);std::vector<int> binv(nprimes);
    std::uint64_t fractions=0,hits=0;
    std::cerr<<"height "<<H<<" box "<<R<<" indices "<<indices.size()<<" primes";
    for(auto&t:tests)std::cerr<<" "<<t.p;
    std::cerr<<"\n";
    for(int b=1;b<H;++b){
        for(int j=0;j<nprimes;++j)binv[j]=tests[j].inv[b%tests[j].p];
        for(int a=b+1;a<=H;++a) {
            if(std::gcd(a,b)>1) continue;
            ++fractions;
            std::fill(bits.begin(),bits.end(),~Bits(0));
            if(indices.size()%64)bits.back()=(Bits(1)<<(indices.size()%64))-1;
            bool good=true;
            for(int j=0;j<nprimes && good;++j){
                auto& z=tests[j];
                if(!binv[j])continue;
                int t=z.mod(1LL*a*binv[j]);
                const Bits* local=z.masks.data()+z.words*t;Bits any=0;
                for(int k=0;k<words;++k){bits[k]&=local[k];any|=bits[k];}
                good=(any!=0);
            }
            if(!good)continue;
            for(int k=0;k<words;++k)while(bits[k]){
                auto idx=indices[64*k+std::countr_zero(bits[k])];
                std::cout<<a<<" "<<b<<" "<<idx[0]<<" "<<idx[1]<<" "<<idx[2]<<"\n";
                bits[k]&=bits[k]-1;++hits;
            }
        }
    }
    std::cerr<<"fractions "<<fractions<<" scenarios "<<fractions*indices.size()<<" survivors "<<hits<<"\n";
}
