#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>

constexpr int H=140;
constexpr int prime=1000003;
int reduce(std::int64_t x){x%=prime;return int(x<0?x+prime:x);}
struct Check{
    int stop,exception,second;std::array<int,H+1> p{},raw{},ratio{},logratio{};
    int latest=0;std::uint64_t visits=0;
    Check(int n,int q,int r):stop(n),exception(q),second(r){
        p[0]=1;for(int w=1;w<=9;w++)for(int j=w;j<=n;j++)p[j]^=p[j-w];
        ratio[0]=1;
    }
    static int factor(int n){
        for(int q=2;q*q<=n;q++)if(n%q==0){
            int r=n;while(r%q==0)r/=q;return r==1?0:r;
        }
        return 0;
    }
    void dfs(int n){
        visits++;int other=factor(n);
        std::int64_t previous=0,oldghost=0;
        for(int i=1;i<n;i++){previous+=raw[i]*ratio[n-i];oldghost+=std::int64_t(ratio[i])*logratio[n-i];}
        for(int a:{-1,1}){
            if(other&&a!=raw[1]*raw[other]*raw[n/other]*((n==exception||n==second)?-1:1))continue;
            raw[n]=a;
            for(int c=-p[n];c<=p[n];c+=2){
                ratio[n]=reduce(c-a-previous);logratio[n]=reduce(std::int64_t(n)*ratio[n]-oldghost);
                if(std::gcd(n,210)==1&&logratio[n])continue;
                latest=std::max(latest,n);if(n<stop)dfs(n+1);
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;int n=atoi(argv[1]),fault=atoi(argv[2]),best=0,sets=0;
    if(n<1||n>H||fault<0||fault>2)return 2;
    std::uint64_t visits=0;
    for(int j=0;j<=n;j++){
        if(j&&(!fault||!Check::factor(j)))continue;
        for(int k=0;k<=n;k++){
            if(k&&(fault<2||!j||k<=j||!Check::factor(k)))continue;
            Check c(n,j,k);c.dfs(1);visits+=c.visits;best=std::max(best,c.latest);sets++;
        }
    }
    std::cout<<"horizon "<<n<<" faults "<<fault<<" placements "<<sets<<" visits "<<visits<<" last "<<best<<"\n";
}
