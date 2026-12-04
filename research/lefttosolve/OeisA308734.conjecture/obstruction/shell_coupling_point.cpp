// Direct point evaluation, independent of the generating-function transform.
// For fixed m, factor every m-z^2 by sieving z at modular square roots.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>

using I=std::int64_t;
I root(I x){I r=std::sqrt(static_cast<long double>(x));while((r+1)*(r+1)<=x)++r;while(r*r>x)--r;return r;}
I modpow(I a,I b,I p){I r=1;for(;b;b/=2){if(b%2)r=r*a%p;a=a*a%p;}return r;}
I modroot(I a,I p){
    if(!a||p==2)return a;
    if(modpow(a,(p-1)/2,p)!=1)return -1;
    if(p%4==3)return modpow(a,(p+1)/4,p);
    I odd=p-1,bits=0;
    while(odd%2==0){odd/=2;++bits;}
    I nonres=2;while(modpow(nonres,(p-1)/2,p)==1)++nonres;
    I c=modpow(nonres,odd,p),x=modpow(a,(odd+1)/2,p),t=modpow(a,odd,p);
    while(t!=1){
        I z=t,i=0;do{z=z*z%p;++i;}while(z!=1);
        assert(i<bits);
        I b=modpow(c,I(1)<<(bits-i-1),p);
        x=x*b%p;c=b*b%p;t=t*c%p;bits=i;
    }
    return x;
}
std::vector<int> primes;
I binary(I m){
    if(!m)return 1;
    assert(m>0);I c=4;
    for(I p:primes){
        if(p*p>m)break;
        int e=0;while(m%p==0){m/=p;++e;}
        if(p%4==3&&e%2)return 0;
        if(p%4==1)c*=e+1;
    }
    return m%4==3?0:(m>1&&m%4==1?2*c:c);
}
I ternary(I m){
    int R=root(m);std::vector<I> rem(R+1);std::vector<int> count(R+1,4);
    for(I z=0;z<=R;++z)rem[z]=m-z*z;
    for(I p:primes){
        if(p>R)break;
        I r=modroot(m%p,p);
        if(r<0)continue;
        for(I j:{r,p-r}){
            if(j==p)continue;
            for(I z=j;z<=R;z+=p){
                if(!rem[z]||!count[z])continue;
                int e=0;while(rem[z]%p==0){rem[z]/=p;++e;}
                if(p%4==3&&e%2)count[z]=0;
                if(p%4==1)count[z]*=e+1;
            }
            if(p==2||r==0)break;
        }
    }
    I result=0;
    for(int z=0;z<=R;++z){
        I c=count[z],s=rem[z];
        if(!s)c=1;else if(s%4==3)c=0;else if(s>1&&s%4==1)c*=2;
        result+=z==0?c:2*c;
    }
    return result;
}
std::vector<I> smoothsq(I n,I p){
    std::vector<I> vals;
    for(I t=1;t<=root(n);t*=2)
        for(I v=t;v<=root(n);v*=p)vals.push_back(v*v);
    return vals;
}
I jacobi(I n){
    I odd=n;while(odd%2==0)odd/=2;
    I s=1,t=odd;
    for(I p:primes){
        if(p*p>t)break;
        I part=1,pk=1;while(t%p==0){t/=p;pk*=p;part+=pk;}s*=part;
    }
    if(t>1)s*=1+t;
    return 8*s*(n==odd?1:3);
}
int main(int argc,char**argv){
    assert(argc==2);
    I n=std::atoll(argv[1]);assert(n>1&&n%4&&n<1000000000000LL);
    int R=root(n);std::vector<bool> flag(R+1,true);
    for(int i=2;i<=R;++i)if(flag[i]){
        primes.push_back(i);
        if(I(i)*i<=R)for(int j=i*i;j<=R;j+=i)flag[j]=false;
    }
    auto u=smoothsq(n,3),v=smoothsq(n,5);
    std::map<I,I> cache;
    std::array<I,8> A{},B{};
    for(int rank:{3,5})for(auto s:(rank==3?u:v)){
        // Legendre lets us skip forbidden ternary residuals without any sieve.
        I m=n-s,clean=m;while(clean && clean%4==0)clean/=4;
        if(clean%8==7)continue;
        if(!cache.count(m))cache[m]=ternary(m);
        (rank==3?A:B)[s%8]+=2*cache[m];
    }
    I J=0;for(I s:u)for(I t:v)if(s+t<=n)J+=4*binary(n-s-t);
    I T=jacobi(n),Us=0,Vs=0;for(I a:A)Us+=a;for(I b:B)Vs+=b;
    __int128_t mass=0;
    for(int a:{0,1,4})for(int b:{0,1,4}){
        int r=(n%8-a-b+16)%8;
        if(r!=3 && r!=6 && r!=7)mass+=__int128_t(A[a])*B[b];
    }
    auto decimal=[](__int128_t v){std::string s;do{s.push_back(char('0'+v%10));v/=10;}while(v);std::reverse(s.begin(),s.end());return s;};
    std::cout<<std::setprecision(15)<<"n="<<n<<" T="<<T<<" U="<<Us<<" V="<<Vs<<" J="<<J
             <<" gated_mass="<<decimal(mass)<<" threshold_one_tenth="<<((__int128_t(10)*T*J>=mass)?"pass":"fail")
             <<" raw_ratio="<<static_cast<long double>(T)*J/Us/Vs
             <<" gated_ratio="<<static_cast<long double>(T)*J/static_cast<long double>(mass)<<"\n";
}
