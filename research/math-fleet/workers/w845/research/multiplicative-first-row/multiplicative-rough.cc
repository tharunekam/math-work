#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
constexpr int N=139;
using U=std::uint64_t;
struct Search{
    std::array<int,N+1> raw{},target{},p{},left{},right{};
    std::array<U,N+1> h{},g{};
    int limit,budget,best=0;U nodes=0,cap;bool hit=false;
    std::string longest,goals;
    Search(int n,int k,U ceiling):limit(n),budget(k),cap(ceiling){
        p[0]=1;for(int d=1;d<=9;d++)for(int i=d;i<=N;i++)p[i]^=p[i-d];
        for(int n=2;n<=N;n++){int d=2;while(n%d)d++;int k=n;while(k%d==0)k/=d;
            if(k>1){left[n]=n/k;right[n]=k;}}
    }
    void visit(int n,int used){
        if(++nodes>cap||hit)return;
        U oldA=0,oldC=0;for(int i=1;i<n;i++){oldA-=U(raw[i])*h[n-i];oldC-=U(target[i])*g[n-i];}
        const int expect=left[n]?raw[1]*raw[left[n]]*raw[right[n]]:0;
        for(int s:{-1,1}){
            const int faults=used+(expect!=0&&expect!=s);if(faults>budget)continue;
            raw[n]=s;h[n]=oldA+U(n)*U(s);
            for(int c=-p[n];c<=p[n];c+=2){
                target[n]=c;g[n]=oldC+U(n)*U(c);
                if(std::gcd(n,210)==1&&h[n]!=g[n])continue;
                if(n>best){best=n;longest.clear();goals.clear();
                    for(int j=1;j<=n;j++){longest+=raw[j]<0?'-':'+';goals+=target[j]<0?'-':target[j]>0?'+':'0';}}
                if(n==limit){hit=true;return;}
                visit(n+1,faults);if(nodes>cap||hit)return;
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;Search s(std::stoi(argv[1]),std::stoi(argv[2]),std::stoull(argv[3]));
    if(s.limit>N)return 2;s.visit(1,0);
    std::cout<<s.limit<<" "<<s.budget<<" "<<s.nodes<<" "<<s.best<<" "<<(s.hit?"hit":s.nodes<=s.cap?"closed":"cap")<<"\n"<<s.longest<<"\n"<<s.goals<<"\n";
}
