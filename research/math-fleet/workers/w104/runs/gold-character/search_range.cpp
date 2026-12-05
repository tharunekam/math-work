// Construct cubic-character Gold six-input witnesses in binary fields of degree below 63.
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
using U=std::uint64_t;
struct Field {
    U top,mod,N;
    U mul(U a,U b) const {
        U v=0;
        while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&top)a^=mod;}
        return v;
    }
    U pow(U a,U e) const {
        U v=1;
        while(e){if(e&1)v=mul(v,a);a=mul(a,a);e>>=1;}
        return v;
    }
};
int main(){
    int n,s,t;
    U mod,ig,w;
    while(std::cin>>n>>s>>t>>mod>>ig>>w){
        Field F{U(1)<<n,mod,(U(1)<<n)-1};
        U D=U(1)<<s, e=(F.N/3)*t, d=D+1+e;
        std::mt19937_64 rng(20261205+97*n+17*s+t);
        bool found=false;
        for(unsigned i=0;i<30000&&!found;i++){
            U x=i<300?i:rng()&F.N;
            U x1=x^1, x2=x^w, x3=x^w^1;
            if(!x||!x1||!x2||!x3)continue;
            U l=F.pow(x,e);
            if(F.pow(x1,e)!=l||F.pow(x2,e)!=l||F.pow(x3,e)!=l)continue;
            U z=F.pow(F.pow(x,D)^x,ig), y=z^w^1;
            if(!y||y==1||F.pow(y,e)!=F.mul(l,w)||F.pow(y^1,e)!=F.mul(l,w^1))continue;
            U b=F.pow(x,d)^F.pow(x1,d);
            std::set<U> pts{x,x1,x2,x3,y,y^1};
            if(pts.size()!=6)return 2;
            for(U v:pts)if((F.pow(v,d)^F.pow(v^1,d))!=b)return 3;
            std::cout<<"{\"n\":"<<n<<",\"s\":"<<s<<",\"t\":"<<t<<",\"modulus\":"<<mod
              <<",\"inputs\":["<<x<<","<<x1<<","<<x2<<","<<x3<<","<<y<<","<<(y^1)
              <<"],\"output\":"<<b<<"}\n"<<std::flush;
            found=true;
        }
        if(!found)std::cerr<<"unresolved "<<n<<" "<<s<<" "<<t<<"\n";
    }
}
