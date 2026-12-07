#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
using M=unsigned;
int pc(M x){return std::popcount(x);}
int fst(M x){return std::countr_zero(x);}
struct Solver{
    std::string base;
    int idx,E=0,need,at=0;
    M old[12][12]{},Y[12]{};
    int degree[12]{},minima[12]{};
    std::uint64_t flagged=0,central=0,regular=0,nodes=0;
    Solver(const std::string&w,int id):base(w),idx(id){
        for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)for(int k=j+1;k<10;k++)
            if(w.at(at++)=='1'){E++;degree[i]++;degree[j]++;degree[k]++;add(i,j,k);}
        need=99-E;
    }
    void add(int i,int j,int k){old[i][j]^=1<<k;old[j][i]^=1<<k;old[i][k]^=1<<j;old[k][i]^=1<<j;old[j][k]^=1<<i;old[k][j]^=1<<i;}
    void mark(M O){
        int A[6],B[4],na=0,nb=0;
        for(int i=0;i<10;i++){if(O>>i&1)A[na++]=i;else B[nb++]=i;}
        flagged++;int SEnd=1<<6;
        for(int S=0;S<SEnd;S++){
            int edge=0;M U[11]{};
            for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,edge++)
               if(S>>edge&1){U[B[a]]|=1<<B[b];U[B[b]]|=1<<B[a];}
            bool legal=true;for(int i:B)for(int j:B)if((U[i]>>j&1)&&(U[i]&U[j]&old[i][j]))legal=false;
            if(!legal)continue;
            M choices[6][16];int sizes[6]={},umax[7]={};
            for(int i=5;i>=0;i--){
                int best=0;
                for(int s=0;s<16;s++){
                    M os=0;for(int j=0;j<4;j++)if(s>>j&1)os|=1<<B[j];
                    bool yes=true;
                    for(M p=os;p;p&=p-1){int v=fst(p);if(U[v]&os&old[A[i]][v])yes=false;}
                    if(!yes||degree[A[i]]+pc(os)<23)continue;
                    choices[i][sizes[i]++]=os;best=std::max(best,pc(os));
                }
                umax[i]=umax[i+1]+best;
            }
            auto restoreC=[&](auto&&self,int i,int used)->void{
                if(used>need||used+umax[i]<need)return;
                if(i==6){
                    central++;
                    for(int j=0;j<10;j++)for(M p=U[j]&(~0u<<(j+1));p;p&=p-1)add(10,j,fst(p));
                    for(int j=0;j<10;j++)minima[j]=33-degree[j]-pc(U[j]);minima[10]=33-need;
                    M can[11];for(int j=0;j<11;j++){Y[j]=0;can[j]=2047u^(1u<<j);}
                    restoreR(O,U,can,0);
                    for(int j=0;j<10;j++)for(M p=U[j]&(~0u<<(j+1));p;p&=p-1)add(10,j,fst(p));
                    return;
                }
                for(int t=0;t<sizes[i];t++){
                    int a=A[i];M set=choices[i][t];U[a]=set;for(M p=set;p;p&=p-1)U[fst(p)]|=1<<a;
                    self(self,i+1,used+pc(set));
                    for(M p=set;p;p&=p-1)U[fst(p)]^=1<<a;U[a]=0;
                }
            };
            restoreC(restoreC,0,pc(S));
        }
    }
    void restoreR(M O,const M*U,M*can,M chosenRows){
        nodes++;
        if(chosenRows==2047){
            regular++;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++)
              std::cout<<(k==11?((Y[i]>>j)&1):((old[i][j]>>k)&1));
            std::cout<<" 10 "<<O<<" 1\n";return;
        }
        int pick=-1,rank=999;
        for(int i=0;i<11;i++)if(!(chosenRows>>i&1)){
            int want=minima[i]-pc(Y[i]),available=pc(can[i]);if(want<0||want>available)return;
            int score=std::min(want,available-want)*15+available;
            if(score<rank){rank=score;pick=i;}
        }
        int i=pick,want=minima[i]-pc(Y[i]);M avail=can[i];
        for(M s=avail;;s=(s-1)&avail){
            if(pc(s)==want){
                M row=s|Y[i];bool yes=true;M next[11];std::copy_n(can,11,next);
                for(M p=row;p;p&=p-1){int j=fst(p);if(row&Y[j]&old[i][j]){yes=false;break;}}
                if(yes){
                    for(int j=0;j<11;j++)next[j]&=~(1u<<i);next[i]=0;Y[i]=row;
                    for(M p=s;p;p&=p-1)Y[fst(p)]|=1u<<i;
                    restoreR(O,U,next,chosenRows|(1u<<i));
                    for(M p=s;p;p&=p-1)Y[fst(p)]^=1u<<i;Y[i]^=s;
                }
            }
            if(!s)break;
        }
    }
};
int main(){
    std::string w;int N=0;std::uint64_t flags=0,central=0,nodes=0,regular=0;
    while(std::getline(std::cin,w)){
        Solver f(w,N++);for(M s=0;s<1024;s++)if(pc(s)==6)f.mark(s);
        flags+=f.flagged;central+=f.central;nodes+=f.nodes;regular+=f.regular;
    }
    std::cerr<<"parents="<<N<<" flags="<<flags<<" centres="<<central<<" nodes="<<nodes<<" regular="<<regular<<"\n";
}
