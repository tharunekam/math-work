#include <set>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>
constexpr int P=65521,G=43,HMAX=137,D=10;
using CA=std::array<int,HMAX+1>;

using U=std::uint64_t;
int norm(long long n){int a=n%P;return a<0?a+P:a;}
U mix(U h,int g){return (h^U(g+131))*0x9e3779b97f4a7c15ULL;}
struct Audit {
    int span;
    CA par{}, rough{};
    std::array<std::unordered_set<U>,G+1> gates;
    std::unordered_map<U,std::vector<U>> goals;
    explicit Audit(int n):span(n){
        par[0]=1;
        for(int w=1;w<=9;w++)for(int i=w;i<=span;i++)par[i]^=par[i-w];
        for(int i=1;i<=span;i++)rough[i]=std::gcd(i,210)==1;
        CA a{},g{};build(1,0,0,a,g);
    }
    void build(int n,U hash,U bits,CA&a,CA&g){
        int z=0;for(int i=1;i<n;i++)z-=a[i]*g[n-i];
        for(int s=-par[n];s<=par[n];s+=2){
            a[n]=s;g[n]=norm(z+n*s);U h=rough[n]?mix(hash,g[n]):hash,mask=bits|(U(s<0)<<(n-1));
            if(rough[n]&&n>=19)gates[n].insert(h);
            if(n==G)goals[h].push_back(mask);else build(n+1,h,mask,a,g);
        }
    }
};
#include "residual-primary.hpp"
struct Pair{
    Isolated auxiliary;U checked=0,admitted=0;
    Audit lib;std::string family;int order,best=0;U mask=0;U get=0,rootpairs=0,vis=0;
    CA a{},u{},c{},v{};
    std::string raw,target;
    Pair(std::string f,int n,int k):lib(n),family(f),order(k){a[0]=1;}
    bool ok(int n,int s){
        if(n==1)return s==1;
        if(family=="anf"){
            if(__builtin_popcount(static_cast<unsigned>(n))<=order)return true;
            int prod=1;for(int z=(n-1)&n;z;z=(z-1)&n)prod*=a[z];
            return s==prod;
        }
        return n%2==0 || s==a[n-1]*(((mask>>(n/2))&1U)?-1:1);
    }
    bool test(int n,bool initial){
        checked++;
        if(initial){
            if(!auxiliary.valid(n,u,v))return false;
        }else{
            for(int d:{2,3,5,7})if(n%d==0 && std::gcd(n/d,210)==1 &&!auxiliary.one(d,n,u,v))return false;
        }
        admitted++;return true;
    }
    void late(int n){
        ++vis;int z=0,w=0;for(int j=1;j<n;j++){z-=a[j]*u[n-j];w-=c[j]*v[n-j];}
        for(int s:{-1,1})if(ok(n,s)){
            a[n]=s;u[n]=norm(z+n*s);
            for(int t=-lib.par[n];t<=lib.par[n];t+=2){c[n]=t;v[n]=norm(w+n*t);
                if(lib.rough[n]&&u[n]!=v[n])continue;
                if(!test(n,false))continue;
                if(n>best){best=n;raw.clear();target.clear();for(int j=1;j<=n;j++){
                    raw+=a[j]<0?'-':'+';target+=c[j]<0?'-':c[j]>0?'+':'0';}}
                if(n<lib.span&&best<lib.span)late(n+1);if(best==lib.span)return;
            }
        }
    }
    void early(int n,U h){
        ++get;int z=0;for(int j=1;j<n;j++)z-=a[j]*u[n-j];
        for(int s:{-1,1})if(ok(n,s)){
            a[n]=s;u[n]=norm(z+n*s);U hx=lib.rough[n]?mix(h,u[n]):h;
            if(n>=19&&lib.rough[n]&&!lib.gates[n].count(hx))continue;
            if(n<G){early(n+1,hx);if(best==lib.span)return;continue;}
            for(U word:lib.goals.at(hx)){bool matched=true;
                for(int i=1;i<=G;i++){c[i]=lib.par[i]*((word>>(i-1)&1)?-1:1);int x=i*c[i];
                    for(int j=1;j<i;j++)x-=c[j]*v[i-j];v[i]=norm(x);
                    if(lib.rough[i]&&u[i]!=v[i]){matched=false;break;}}
                if(matched){rootpairs++;if(!test(G,true))continue;best=std::max(best,G);late(G+1);}
                if(best==lib.span)return;
            }
        }
    }
    void run(){
        int len=(lib.span+1)/2;
        std::set<U> masks;
        if(family=="period"){
            for(int p=1;p<=order;p++)for(int q=2;q<(1<<p);q+=2){
                U bits=0;for(int j=0;j<len;j++)bits|=U((q>>(j%p))&1U)<<j;masks.insert(bits);
            }
        }else if(family=="difference"){
            // Seed and feedback are arbitrary. Integrate the difference sequence
            // from the prescribed value rho_0=+1.
            for(int rec=0;rec<(1<<order);rec++)for(int seed=0;seed<(1<<order);seed++){
                U diff=seed;
                for(int j=order;j<len-1;j++)diff|=U(__builtin_parity(static_cast<unsigned>(diff>>(j-order))&rec))<<j;
                U code=0;int sign=0;
                for(int j=1;j<len;j++){sign^=(diff>>(j-1))&1U;code|=U(sign)<<j;}
                if(code)masks.insert(code);
            }
        }else if(family=="walsh"){
            int width=0;while((1<<width)<len)width++;
            for(int rel=1;rel<(1<<width);rel++){
                U code=0;for(int j=0;j<len;j++)code|=U(__builtin_parity(j&rel))<<j;
                masks.insert(code);
            }
        }else if(family!="anf")std::abort();
        // The zero mask has constant odd ghost 1. Check it separately.
        U constant=0;for(int n=1;n<=G;n++)if(lib.rough[n])constant=mix(constant,1);
        if(lib.goals.count(constant))std::abort();
        if(family=="anf")early(1,0);
        else for(U fixed:masks){mask=fixed;early(1,0);if(best==lib.span)break;}
        std::cout<<"checks "<<checked<<" admitted "<<admitted<<" family "<<family<<" d "<<order<<" horizon "<<lib.span<<" nonzero_masks "<<masks.size()
            <<" early "<<get<<" join "<<rootpairs<<" late "<<vis<<" last "<<best<<"\n"
            <<raw<<"\n"<<target<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;int d=std::atoi(argv[2]),h=std::atoi(argv[3]);
    if(d<1||d>12||h<43||h>119)return 2;
    Pair p(argv[1],h,d);p.run();
}
