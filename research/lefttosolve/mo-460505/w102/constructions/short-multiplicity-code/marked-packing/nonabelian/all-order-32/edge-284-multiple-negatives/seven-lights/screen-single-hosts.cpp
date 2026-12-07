#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
const int N=2187;static int16_t A[N][N],minusV[N],R[N],plusR[N][N],subR[N][N];
array<int,2> sec(int u,int v){return {plusR[u][v],subR[u][v]};}
struct Quad{int h;array<int,3>m;};

int main(int argc,char**argv){if(argc!=7)return 1;ifstream input(argv[1]);ofstream out(argv[2]);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=(x%3+y%3)%3+3*A[x/3][y/3];
 for(int x=0;x<N;x++){minusV[x]=A[x][x];R[x]=min(x,int(minusV[x]));}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){plusR[x][y]=R[A[x][y]];subR[x][y]=R[A[x][minusV[y]]];}
 int cid,n,zpin;while(input>>cid>>zpin>>n){
  vector<int>C(n);array<array<int,4>,15>B;vector<int>X;for(int&v:C)input>>v;for(auto&b:B)for(int&v:b)input>>v;
  if(cid<atoi(argv[3])||cid>atoi(argv[4]))continue;
  array<bool,N>fixed{},blocked{};array<int,N>owner{};array<array<bool,N>,6> covered{};
  for(int u:C)fixed[u]=blocked[u]=true;
  for(int a:C)for(int b:C)if(a<b)for(int s:sec(a,b))blocked[s]=true;
  for(auto&b:B){for(int i=0;i<6;i++)if(find(b.begin(),b.end(),C[i])!=b.end())for(int a:b)covered[i][a]=true;
   for(int a:b)for(int c:b)if(a<c)for(int s:sec(a,c))owner[s]|=64;}
  for(int h=0;h<6;h++)for(int a:C)if(a!=C[h]&&!covered[h][a])for(int q:sec(C[h],a))owner[q]|=1<<h;
  for(int y=1;y<N;y++)if(R[y]==y&&!blocked[y]&&!owner[y]){
   bool possible=true;
   for(int h=0;h<6;h++)for(int t:sec(C[h],y))if(owner[t]&~(1<<h))possible=false;
   if(possible)X.push_back(y);
  }
  int piv=0,passed=0;
  for(int z=1;z<N;z++)if(z==R[z]&&!blocked[z]){
   if(z!=zpin)continue;
   array<bool,N>P{},permitted{};bool ok=true;
   for(int a:C)for(int q:sec(z,a)){if(owner[q])ok=false;P[q]=true;}
   if(!ok)continue;
   ++piv;vector<int>poss;vector<int>all(C.begin(),C.end());
   for(int a:X){if(a==z||P[a])continue;bool good=true;
    for(int q:sec(z,a))if(fixed[q]||owner[q])good=false;
    for(int h=0;h<6;h++)for(int q:sec(C[h],a))if(P[q]||q==z)good=false;
    if(good){poss.push_back(a);all.push_back(a);}
   }
   for(int a:all)permitted[a]=true;
   sort(all.begin(),all.end());vector<Quad>Q;
   for(int h=0;h<6;h++)for(size_t i=0;i<all.size();i++){int a=all[i];if(covered[h][a]||a==C[h])continue;
    for(size_t j=i+1;j<all.size();j++){int b=all[j];if(covered[h][b]||b==C[h])continue;
     for(int x:{C[h],int(minusV[C[h]])})for(int y:{a,int(minusV[a])}){
      int c=R[A[A[x][y]][b]];if(c<=b||!permitted[c]||covered[h][c]||c==C[h])continue;
      array<int,4>d{C[h],a,b,c};array<int,12> nonshort{};int sz=0;bool pass=true;
      for(int u=0;u<4&&pass;u++)for(int v=0;v<u&&pass;v++)for(int q:sec(d[u],d[v])){
       if(q==z||fixed[q]||P[q]||(owner[q]&~(1<<h))||find(d.begin(),d.end(),q)!=d.end()){pass=false;break;}nonshort[sz++]=q;
      }
      for(int u:{a,b,c})if(pass){
       for(int q:sec(z,u))if(find(nonshort.begin(),nonshort.begin()+sz,q)!=nonshort.begin()+sz||find(d.begin(),d.end(),q)!=d.end())pass=false;
       for(int k=0;k<6;k++)if(k!=h)for(int q:sec(C[k],u)){
        if(find(nonshort.begin(),nonshort.begin()+sz,q)!=nonshort.begin()+sz||find(d.begin(),d.end(),q)!=d.end())pass=false;
       }
      }
      if(pass)Q.push_back({h,{a,b,c}});
     }
    }
   }
   array<array<int,N>,6>deg{};
   for(auto&quad:Q)for(int u:quad.m)deg[quad.h][u]++;
   int least=10000000,mh=0,mp=0;
   for(int i=0;i<6;i++)for(int u:C)if(u!=C[i]&&!covered[i][u]&&least>deg[i][u]){least=deg[i][u];mh=i;mp=u;}
   out<<cid<<' '<<z<<' '<<Q.size()<<' '<<poss.size()<<' '<<mh<<' '<<mp<<' '<<least<<'\n';
  }
 }
}
