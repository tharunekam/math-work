#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>
using U=uint64_t;using I=__int128_t;using UU=__uint128_t;
using Factors=std::vector<std::pair<U,int>>;
struct Triple {U x,y,z,g,h;};
struct Tot {U products=0, triples=0,near=0,products2=0,root_mod=0,pairs=0,integral=0,positive=0,split=0,five=0,six=0;};
static Tot tot;
static bool signed_cubics=false;
static std::string str(I n){if(n<0)return "-"+str(-n);std::string s;do{s.push_back('0'+n%10);n/=10;}while(n);return {s.rbegin(),s.rend()};}
static U root(UU n){U k=static_cast<U>(sqrtl(static_cast<long double>(n)));while(UU(k)*k>n)--k;while(UU(k+1)*(k+1)<=n)++k;return k;}
static U inv(U a,U m){I r=a,s=m,x=1,y=0;while(s){I q=r/s,t=r-q*s;r=s;s=t;t=x-q*y;x=y;y=t;}if(r!=1)std::abort();x%=m;return x<0?x+m:x;}
static std::vector<U> divisors(const Factors& f){
    std::vector<U>d{1};
    for(auto [p,e]:f){auto n=d.size();U q=1;for(int j=0;j<e;j++){q*=p;for(size_t k=0;k<n;k++)d.push_back(d[k]*q);}}
    std::sort(d.begin(),d.end());return d;
}
static std::vector<U> rootsUnity(const Factors& f) {
    std::vector<U> r{0};U m=1;
    for(auto [p,e]:f){
        U q=1;for(int j=0;j<e;j++)q*=p;
        std::vector<U> z{1};if(q>2)z.push_back(q-1);
        if(p==2&&e>=3){z.push_back(q/2-1);z.push_back(q/2+1);}
        auto w=inv(m%q,q);std::vector<U> n;
        for(auto a:r)for(auto b:z){U k=(UU((b+q-a%q)%q)*w)%q;n.push_back(a+k*m);}
        r.swap(n);m*=q;
    }return r;
}
static bool check_split(I A,I B,U C,const Triple&u,const Triple&v,U n,I m1,I m2){
    for(U a=1;UU(a)*a*a<C;++a){
        if(C%a||I(a)*a*a-A*a*a+B*a-C)continue;
        U left=C/a;I sum=A-a,D=sum*sum-4*left;
        if(D<=0)continue;
        U k=root(D);if(I(k)*k!=D||(sum-k)%2)continue;
        I b=(sum-k)/2,c=(sum+k)/2;if(b<=a||c<=b||b*c!=left)continue;
        std::vector<U> xs={u.x,u.y,u.z,v.x,v.y,v.z};
        std::sort(xs.begin(),xs.end());auto it=std::unique(xs.begin(),xs.end());xs.erase(it,xs.end());
        for(auto x:xs){mpz_class value=(mpz_class(a)*x+1)*(mpz_class(str(b))*x+1)*(mpz_class(str(c))*x+1);
            if(!mpz_perfect_square_p(value.get_mpz_t()))std::abort();}
        ++tot.split;if(xs.size()==5)++tot.five;if(xs.size()==6)++tot.six;
        std::cout<<a<<" "<<str(b)<<" "<<str(c)<<" "<<xs.size();for(auto x:xs)std::cout<<" "<<x;
        std::cout<<" intercept="<<n<<" slopes="<<str(m1)<<","<<str(m2)<<std::endl;
        return true;
    }
    return false;
}
static void signed_split(I A,I B,U C,const Triple&u,const Triple&v,U n,I m1,I m2){
    std::array<U,6> xs={u.x,u.y,u.z,v.x,v.y,v.z};std::sort(xs.begin(),xs.end());
    if(std::adjacent_find(xs.begin(),xs.end())!=xs.end())return;
    for(U v0=1;UU(v0)*v0*v0<=C;v0++)if(C%v0==0)for(int sign:{-1,1}){
        I a=I(v0)*sign;
        if(a*a*a-A*a*a+B*a-C)continue;
        I T=I(C)/a,S=A-a,ds=S*S-4*T;
        if(ds<=0)continue;
        U k=root(ds);if(I(k)*k!=ds||(S-k)%2)continue;
        I b=(S-k)/2,c=(S+k)/2;if(a==b||a==c||!b||!c||b*c!=T)continue;
        std::array<I,3> abc={a,b,c};std::sort(abc.begin(),abc.end());
        ++tot.split;
        for(auto x:xs){
            mpz_class z=(mpz_class(str(a))*x+1)*(mpz_class(str(b))*x+1)*(mpz_class(str(c))*x+1);
            if(z<0||!mpz_perfect_square_p(z.get_mpz_t()))std::abort();
        }
        std::cout<<str(abc[0])<<" "<<str(abc[1])<<" "<<str(abc[2]);
        for(auto x:xs)std::cout<<" "<<x;
        std::cout<<" "<<n<<" "<<str(m1)<<" "<<str(m2)<<std::endl;
        if(abc[0]>0)++tot.six;
        return;
    }
}
static void pairCheck(U P,U n,U C,const Triple &u,const Triple&v){
    I dh=I(u.h)-v.h,dg=I(u.g)-v.g;
    if(!dh||dh%I(n))return;
    ++tot.pairs;
    I d=dh/I(n);if((2*dg)%d||(I(C)*d)%2)return;
    I sum=-2*dg/d,diff=-I(C)*d/2;
    if((sum+diff)%2)return;
    I m1=(sum+diff)/2,m2=(sum-diff)/2;tot.integral++;
    I A=2*I(n)*m1+I(C)*u.h,B=m1*m1-I(C)*u.g;
    if(signed_cubics){signed_split(A,B,C,u,v,n,m1,m2);return;}
    if(A<6||A>C||B<11||6*B>11*I(C))return;
    if(A!=2*I(n)*m2+I(C)*v.h||B!=m2*m2-I(C)*v.g)std::abort();
    ++tot.positive;check_split(A,B,C,u,v,n,m1,m2);
}
static void run(U P,const Factors& f){
    ++tot.products;
    const auto d=divisors(f);std::vector<Triple> hits;
    for(size_t i=0;i<d.size();i++){
        U x=d[i];if(UU(x)*x*x>=P)break;
        U yz=P/x;
        for(size_t j=i+1;j<d.size();j++){U y=d[j];if(UU(y)*y>=yz)break;
            if(!signed_cubics && y>4*x+1)break;
            if(yz%y)continue;
            U z=yz/y;tot.triples++;
            U g=x+y+z,h=x*y+x*z+y*z;
            I E=I(h)*h-4*I(P)*g;
            if(!signed_cubics && (E<=0||9*E>=18*I(h)+66*I(P)+6*I(g)+11))continue;
            hits.push_back({x,y,z,g,h});tot.near++;
        }
    }
    if(hits.size()<2)return;
    tot.products2++;
    std::sort(hits.begin(),hits.end(),[](auto&a,auto&b){return a.h<b.h;});
    const U bound=hits.back().h-hits.front().h;
    for(auto r:rootsUnity(f)){
        for(U n=r;n<=bound;n+=P){
            if(n<2)continue;
            U C=(UU(n)*n-1)/P;
            if(C<(signed_cubics?1:6))continue;
            tot.root_mod++;
            for(size_t i=0;i<hits.size();i++)for(size_t j=i+1;j<hits.size();j++)
                if((hits[j].h-hits[i].h)%n==0)pairCheck(P,n,C,hits[i],hits[j]);
        }
    }
}
static void stats(){
    std::cerr<<"products="<<tot.products<<" triples_after_ratio="<<tot.triples<<" triples_after_quadratic="<<tot.near<<" products_with_two_triples="<<tot.products2
      <<" CRT_intercepts_within_spread="<<tot.root_mod<<" input_pairs_after_h_congruence="<<tot.pairs<<" paired_integer_slopes="<<tot.integral
      <<" admissible_elementary_coefficient_bounds="<<tot.positive<<" integer_split_models="<<tot.split<<" five="<<tot.five<<" six="<<tot.six<<"\n";
}
int main(int argc,char**argv){
    if(argc<3)return 2;
    std::string mode=argv[1];
    if(std::string(argv[argc-1])=="signed"){signed_cubics=true;--argc;}
    if(mode=="initial"){
        U N=std::stoull(argv[2]);if(N>5000000)return 2;
        std::vector<uint32_t>spf(N+1);
        for(U p=2;p<=N;p++)if(!spf[p])for(U k=p;k<=N;k+=p)if(!spf[k])spf[k]=p;
        for(U n=1;n<=N;n++){U rem=n;Factors f;while(rem>1){U p=spf[rem];int e=0;do{rem/=p;++e;}while(rem%p==0);f.push_back({p,e});}run(n,f);}
    }else if(mode=="smooth"){
        if(argc!=5)return 2;
        U lo=std::stoull(argv[2]),hi=std::stoull(argv[3]),smooth=std::stoull(argv[4]);
        if(hi>1000000000000000ULL||lo>hi||smooth>31)return 2;
        std::vector<U>pr;for(U p=2;p<=smooth;p++){bool ok=true;for(U k=2;k*k<=p;k++)if(p%k==0)ok=false;if(ok)pr.push_back(p);}
        Factors f;
        auto gen=[&](auto&&self,size_t idx,U n)->void{
            if(idx==pr.size()){if(n>=lo)run(n,f);return;}
            self(self,idx+1,n);U p=pr[idx];f.push_back({p,0});while(n<=hi/p){n*=p;f.back().second++;self(self,idx+1,n);}f.pop_back();
        };gen(gen,0,1);
    }else return 2;
    stats();
}
