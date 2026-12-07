#include <set>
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
#include <tuple>
#include <stdexcept>
int main(int argc,char**argv){if(argc!=7&&argc!=8)return 1;set<pair<int,int>> assigned;if(argc==8){ifstream manifest(argv[7]);int i,z;while(manifest>>i>>z)assigned.emplace(i,z);}ifstream input(argv[1]);ofstream out(argv[2]);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=(x%3+y%3)%3+3*A[x/3][y/3];
 for(int x=0;x<N;x++){minusV[x]=A[x][x];R[x]=min(x,int(minusV[x]));}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){plusR[x][y]=R[A[x][y]];subR[x][y]=R[A[x][minusV[y]]];}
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
   sort(all.begin(),all.end());vector<Quad>Q;
   for(int h=0;h<5;h++)for(size_t i=0;i<all.size();i++){int a=all[i];if(covered[h][a]||a==C[h])continue;
    for(size_t j=i+1;j<all.size();j++){int b=all[j];if(covered[h][b]||b==C[h])continue;
     for(int x:{C[h],int(minusV[C[h]])})for(int y:{a,int(minusV[a])}){
      int c=R[A[A[x][y]][b]];if(c<=b||!permitted[c]||covered[h][c]||c==C[h])continue;
      array<int,4>d{C[h],a,b,c};array<int,12> nonshort{};int sz=0;bool pass=true;
      for(int u=0;u<4&&pass;u++)for(int v=0;v<u&&pass;v++)for(int q:sec(d[u],d[v])){
       if(q==z||fixed[q]||P[q]||(owner[q]&~(1<<h))||find(d.begin(),d.end(),q)!=d.end()){pass=false;break;}nonshort[sz++]=q;
      }
      for(int u:{a,b,c})if(pass){
       for(int q:sec(z,u))if(find(nonshort.begin(),nonshort.begin()+sz,q)!=nonshort.begin()+sz||find(d.begin(),d.end(),q)!=d.end())pass=false;
       for(int k=0;k<5;k++)if(k!=h)for(int q:sec(C[k],u)){
        if(find(nonshort.begin(),nonshort.begin()+sz,q)!=nonshort.begin()+sz||find(d.begin(),d.end(),q)!=d.end())pass=false;
       }
      }
      if(pass)Q.push_back({h,{a,b,c}});
     }
    }
   }

   vector<Quad> signedQ=move(Q);
   {   vector<Quad> Q;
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

   auto order=[](const Quad& x,const Quad& y){return tie(x.h,x.m)<tie(y.h,y.m);};
   sort(signedQ.begin(),signedQ.end(),order);
   if(signedQ.size()!=Q.size())throw runtime_error("different number of quadrangles");
   uint64_t signature=14695981039346656037ull;
   for(size_t q=0;q<Q.size();q++){
    if(signedQ[q].h!=Q[q].h||signedQ[q].m!=Q[q].m)throw runtime_error("physical quadrangles differ");
    if(q&&Q[q-1].h==Q[q].h&&Q[q-1].m==Q[q].m)throw runtime_error("duplicate physical quadrangle");
    for(int u:{Q[q].h,Q[q].m[0],Q[q].m[1],Q[q].m[2]}){signature^=(u&255);signature*=1099511628211ull;signature^=(u>>8);signature*=1099511628211ull;}
   }
   if(atoi(argv[6])==1)for(auto& q:signedQ)out<<"Q "<<q.h<<' '<<q.m[0]<<' '<<q.m[1]<<' '<<q.m[2]<<'\n';
   out<<cid<<' '<<z<<' '<<signedQ.size()<<' '<<hex<<signature<<dec<<'\n'<<flush;
   }
  }
  cout<<cid<<" pivots "<<piv<<" survived "<<passed<<endl;
 }
}
