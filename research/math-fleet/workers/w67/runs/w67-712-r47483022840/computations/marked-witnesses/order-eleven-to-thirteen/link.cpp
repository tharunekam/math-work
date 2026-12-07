#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using M=unsigned;
int pc(M x){return std::popcount(x);}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int n=std::stoi(argv[1]),p=std::stoi(argv[2]),r=n-p;
    if(r<1||r>3||n>15)return 2;
    int maxE=0,index=0;std::uint64_t flags=0;std::string w;
    std::array<std::uint64_t,300> counts{};
    while(std::getline(std::cin,w)){
        int pos=0,e=0;M L[16][16]={};
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
            if(w.at(pos++)=='0')continue;
            ++e;L[a][b]|=1u<<c;L[a][c]|=1u<<b;L[b][c]|=1u<<a;
        }
        for(M R=0;R<1u<<n;R++){
            if(pc(R)!=r)continue;
            M O=((1u<<n)-1)^R,I[3]={};
            int pair=0;bool isTriple=false;int rs[3],k=0;
            for(int i=0;i<n;i++)if(R>>i&1)rs[k++]=i;
            for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)I[pair++]=L[rs[i]][rs[j]]&O;
            if(r==3)isTriple=(L[rs[0]][rs[1]]>>rs[2])&1;
            int best=-1,selected=0;
            for(int S=0;S<(1<<pair);S++){
                if(S==7&&isTriple)continue;
                M cover=0;for(int i=0;i<pair;i++)if(S>>i&1)cover|=I[i];
                int loss=pc(cover)+(S==7?pc(I[0]&I[1]&I[2]):0);
                int total=e+pc(S)+r*p-loss;
                if(total>best){best=total;selected=S;}
            }
            if(best>maxE){maxE=best;std::cout<<index<<' '<<e<<' '<<O<<' '<<selected<<' '<<maxE<<'\n';}
            flags++;counts[best]++;
        }
        index++;
    }
    std::cerr<<"parents="<<index<<" flags="<<flags<<" maximum="<<maxE<<" maximizers="<<counts[maxE]<<"\n";
}
