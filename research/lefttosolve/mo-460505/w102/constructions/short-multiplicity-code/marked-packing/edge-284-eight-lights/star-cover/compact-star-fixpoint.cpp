#include <set>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
const int N=2187;static int16_t A[N][N],minusV[N],R[N];
template<bool Minus>struct SignedAdd {
 struct Row {int x;int operator[](int y)const{return R[A[x][Minus?minusV[y]:y]];}};
 Row operator[](int x)const{return {x};}
};
static SignedAdd<false> plusR;static SignedAdd<true> subR;
array<int,2> sec(int u,int v){return {plusR[u][v],subR[u][v]};}
struct Quad{int h;array<int,3>m;};
#include "compact-star-fixpoint.hpp"
int main(int argc,char**argv){if(argc!=7&&argc!=8)return 1;set<pair<int,int>> assigned;if(argc==8){ifstream manifest(argv[7]);int i,z;while(manifest>>i>>z)assigned.emplace(i,z);}ifstream input(argv[1]);ofstream out(argv[2]);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=(x%3+y%3)%3+3*A[x/3][y/3];
 for(int x=0;x<N;x++){minusV[x]=A[x][x];R[x]=min(x,int(minusV[x]));}

 int cid,n;while(input>>cid>>n){
  array<int,20>C;array<array<int,4>,10>B;vector<int>X(n);for(int&v:C)input>>v;for(auto&b:B)for(int&v:b)input>>v;for(int&v:X)input>>v;
  if(cid<atoi(argv[3])||cid>atoi(argv[4]))continue;
  array<bool,N>fixed{},blocked{};array<int,N>owner{};array<array<bool,N>,5> covered{};
  for(int u:C)fixed[u]=blocked[u]=true;
  for(int a:C)for(int b:C)if(a<b)for(int s:sec(a,b))blocked[s]=true;
  for(auto&b:B){for(int i=0;i<5;i++)if(find(b.begin(),b.end(),C[i])!=b.end())for(int a:b)covered[i][a]=true;
   for(int a:b)for(int c:b)if(a<c)for(int s:sec(a,c))owner[s]|=32;}
  for(int h=0;h<5;h++)for(int a:C)if(a!=C[h]&&!covered[h][a])for(int q:sec(C[h],a))owner[q]|=1<<h;
  int piv=0,passed=0;
  for(int z=1;z<N;z++)if(z==R[z]&&!blocked[z]){
   if(atoi(argv[5])>=0&&z!=atoi(argv[5]))continue;if(argc==8&&!assigned.count({cid,z}))continue;
   array<bool,N>P{},permitted{};bool ok=true;
   for(int a:C)for(int q:sec(z,a)){if(owner[q])ok=false;P[q]=true;}
   if(!ok)continue;
   ++piv;vector<int>poss;vector<int>all(C.begin(),C.end());
   for(int a:X){if(a==z||P[a])continue;bool good=true;
    for(int q:sec(z,a))if(fixed[q]||owner[q])good=false;
    for(int h=0;h<5;h++)for(int q:sec(C[h],a))if(P[q]||q==z)good=false;
    if(good){poss.push_back(a);all.push_back(a);}
   }
   for(int a:all)permitted[a]=true;
   vector<Quad> Q;
   for(int h=0;h<5;h++){
    const int H=C[h];
    vector<int> representatives;array<int,N> quotient{};
    for(int v=0;v<N;v++){
     quotient[v]=min(int(R[v]),min(int(plusR[H][v]),int(subR[H][v])));
     if(quotient[v]==v&&v>0)representatives.push_back(v);
    }
    if(representatives.size()!=364)throw runtime_error("quotient size");
    for(int a:representatives)for(int b:representatives)if(a<b){
     int c=quotient[A[a][b]],d=quotient[A[a][minusV[b]]];
     if(c<b||d<b)continue;
     array<int,13> plane{};plane[0]=H;int at=1,required=0;bool valid=true;
     array<int,12> choices{};int count=0;
     for(int e:{a,b,c,d})for(int v:{e,int(plusR[e][H]),int(subR[e][H])}){
      plane[at++]=v;
      if(v==z||P[v]||(owner[v]&~(1<<h))||(fixed[v]&&covered[h][v]))valid=false;
      required+=fixed[v];
      if(permitted[v]&&!covered[h][v])choices[count++]=v;
     }
     if(!valid||required>3||count<3)continue;
     auto inside=[&](int v){return find(plane.begin(),plane.end(),v)!=plane.end();};
     for(int i=0;i<count;i++)for(int j=i+1;j<count;j++)for(int k=j+1;k<count;k++){
      const int x=choices[i],y=choices[j],w=choices[k];
      if(fixed[x]+fixed[y]+fixed[w]!=required)continue;
      array<int,4> t{H,x,y,w};bool ok=true;
      for(int s=0;s<4;s++)for(int l=0;l<s;l++)for(int v:sec(t[s],t[l]))
       if(find(t.begin(),t.end(),v)!=t.end())ok=false;
      if(!ok)continue;
      for(int u:{x,y,w}){
       for(int v:sec(z,u))if(inside(v))ok=false;
       for(int g=0;g<5;g++)if(g!=h)for(int v:sec(C[g],u))if(inside(v))ok=false;
      }
      if(ok){array<int,3> l{x,y,w};sort(l.begin(),l.end());Q.push_back({h,l});}
     }
    }
   }
   sort(Q.begin(),Q.end(),[](const Quad& x,const Quad& y){return tie(x.h,x.m)<tie(y.h,y.m);});
   int passnum=0,mincount=0,active=0,left=0;
   while(true){++passnum;array<array<int,N>,5> ability{};active=0;
    for(auto&o:Q)if(permitted[o.m[0]]&&permitted[o.m[1]]&&permitted[o.m[2]]){active++;for(int p:o.m)ability[o.h][p]++;}
    mincount=100000;for(int h=0;h<5;h++)for(int p:C)if(p!=C[h]&&!covered[h][p])mincount=min(mincount,ability[h][p]);
    if(!mincount)break;
    bool changed=false;for(int p:poss)if(permitted[p])for(int h=0;h<5;h++)if(!ability[h][p]){permitted[p]=false;changed=true;break;}
    if(!changed)break;
   }
   for(int p:poss)left+=permitted[p];bool survives=mincount>0&&left>=17;if(survives)passed++;
   vector<Quad> activeQ;for(auto&f:Q)if(permitted[f.m[0]]&&permitted[f.m[1]]&&permitted[f.m[2]])activeQ.push_back(f);
   vector<int> aux;for(int p:poss)if(permitted[p])aux.push_back(p);
   StarSearch search(C,B,z,activeQ,aux,strtoull(argv[6],nullptr,10));search.run(out,cid);
  }
  cout<<cid<<" pivots "<<piv<<" survived "<<passed<<endl;
 }
}
