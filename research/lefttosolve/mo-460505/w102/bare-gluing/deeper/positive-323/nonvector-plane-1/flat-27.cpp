#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

int plus3(int a,int b) {
    int x=0;
    for (int power=1;power<=729;power*=3) {
        x+=power*((a%3+b%3)%3);
        a/=3;b/=3;
    }
    return x;
}
int direction(int a,int b){
    const int d=plus3(a,plus3(b,b));
    return std::min(d,plus3(d,d));
}
int main(){
    int nroot,nextra;
    std::cin>>nroot>>nextra;
    assert(nroot==23 && nextra>=4);
    std::vector<int> P(nroot),U(nextra);
    for(int& y:P)std::cin>>y;
    for(int& y:U)std::cin>>y;
    std::array<int,2187> fixed{},bit{};
    for(int j=0;j<nroot;j++)for(int i=0;i<j;i++)fixed[direction(P[i],P[j])]++;
    int deficient=0;
    for(int d=1;d<2187;d++)if(fixed[d]==2)bit[d]=1<<deficient++;
    assert(deficient==13);
    const int required=(1<<deficient)-1;
    std::vector<int> via(nextra);
    std::vector<std::vector<int>> byPair(nextra,std::vector<int>(nextra));
    for(int j=0;j<nextra;j++){
        for(int x:P)via[j]|=bit[direction(x,U[j])];
        for(int i=0;i<j;i++)byPair[j][i]=bit[direction(U[i],U[j])];
    }
    std::uint64_t tests=0,covered=0,accepted=0;
    for(int d=3;d<nextra;d++)for(int c=2;c<d;c++){
        const int m2=via[d]|via[c]|byPair[d][c];
        for(int b=1;b<c;b++){
            const int m3=m2|via[b]|byPair[d][b]|byPair[c][b];
            for(int a=0;a<b;a++){
                ++tests;
                const int m=m3|via[a]|byPair[d][a]|byPair[c][a]|byPair[b][a];
                if(m!=required)continue;
                ++covered;
                std::vector<int> extra={U[a],U[b],U[c],U[d]};
                auto cnt=fixed;
                for(int j=0;j<4;j++){
                    for(int x:P)cnt[direction(x,extra[j])]++;
                    for(int i=0;i<j;i++)cnt[direction(extra[i],extra[j])]++;
                }
                bool ok=true;
                for(int h:cnt)if(h!=0&&h!=1&&h!=3&&h!=27){ok=false;break;}
                if(ok){++accepted;std::cout<<"candidate "<<U[a]<<' '<<U[b]<<' '<<U[c]<<' '<<U[d]<<'\n';}
            }
        }
    }
    std::cout<<"tested "<<tests<<" covered13 "<<covered<<" all-multiplicities "<<accepted<<'\n';
}
