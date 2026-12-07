#define main rank_unused
#include "rank-streamed.cc"
#undef main
#include "physical-ghost.hpp"
#include "isolated-prime-rows.hpp"
struct Pair{
    Isolated iso;U isoPassed=0;Physical physics;int cap;long long limit;U pass=0,unknown=0,tries=0;Audit lib;int period,mask,best=0;U get=0,rootpairs=0,vis=0;
    CA a{},u{},c{},v{};
    std::string raw,target;
    Pair(int n,int k):lib(4,n),period(k){a[0]=1;}
    bool ok(int n,int s){
        if(n==1)return s==1;
        if(__builtin_popcount(static_cast<unsigned>(n))<=period)return true;
        int prod=1;
        for(int z=(n-1)&n;z;z=(z-1)&n)prod*=a[z];
        return s==prod;
    }
    bool compatible(int n){
        tries++;if(!iso.valid(n,u,v))return false;isoPassed++;int z=limit?physics.hit(u,v,n,limit):1;if(z<0)unknown++;if(z>0)pass++;return z!=0;
    }
    void late(int n){
        ++vis;int z=0,w=0;for(int j=1;j<n;j++){z-=a[j]*u[n-j];w-=c[j]*v[n-j];}
        for(int s:{-1,1})if(ok(n,s)){
            a[n]=s;u[n]=norm(z+n*s);
            for(int t=-lib.par[n];t<=lib.par[n];t+=2){c[n]=t;v[n]=norm(w+n*t);
                if(lib.rough[n]&&u[n]!=v[n])continue;
                if((n==47||n==53||n==59||n==67||n==79||n==97||n==lib.span)&&!compatible(n))continue;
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
                if(matched){rootpairs++;if(!compatible(cap))continue;best=std::max(best,G);late(G+1);}
                if(best==lib.span)return;
            }
        }
    }
    void run(){
        early(1,0);
        std::cout<<"iso "<<isoPassed<<" passes "<<pass<<" unknown "<<unknown<<" checks "<<tries<<" ANF degree "<<period<<" span "<<lib.span<<" early "<<get<<" pairs "<<rootpairs<<" visits "<<vis<<" best "<<best<<"\n"<<raw<<"\n"<<target<<"\n";
    }
};
int main(int argc,char**argv){if(argc!=5)return 2;Pair p(atoi(argv[2]),atoi(argv[1]));p.cap=atoi(argv[3]);p.limit=atoll(argv[4]);p.run();}
