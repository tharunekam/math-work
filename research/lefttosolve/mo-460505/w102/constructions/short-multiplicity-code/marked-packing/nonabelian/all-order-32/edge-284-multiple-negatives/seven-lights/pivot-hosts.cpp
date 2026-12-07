#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187;
struct Field {
 vector<short> plus;array<int,N> n{},c{};
 Field():plus(N*N){for(int a=0;a<N;a++)for(int b=0;b<N;b++)plus[a*N+b]=(a%3+b%3)%3+3*plus[(a/3)*N+b/3];for(int a=0;a<N;a++){n[a]=plus[a*N+a];c[a]=min(a,n[a]);}}
 int sec(int a,int b)const{return c[plus[a*N+b]];}
};
using Arr=array<unsigned char,N>;
struct Options{int n=0,lo=0,uncovered=0,available=0;};
Options check(const Field&F,int z,const set<int>&K,const set<int>&O,const array<int,20>&x,const array<array<int,4>,15>&B){
  Arr cap{},bad{},known{},max{},inK{},isHost{};
  for(int a:K){known[a]=1;for(int b:K)if(b<a){cap[F.sec(a,b)]=cap[F.sec(a,F.n[b])]=1;}
   cap[F.sec(a,z)]=cap[F.sec(a,F.n[z])]=1;}
  for(int a:O)bad[a]=1;
  for(int i=0;i<6;i++)max[x[i]]=1;
  array<int,N>group{};array<array<int,3>,N>lifts{};
  vector<int>axes;Arr free{},canShort{};array<int,N>member{};
  for(int a=1;a<N;a++)if(F.c[a]==a&&a!=z&&!group[a]){
   int b=F.sec(a,z),c=F.sec(a,F.n[z]);int id=a;
   group[a]=group[b]=group[c]=id;axes.push_back(id);lifts[id]={a,b,c};
   if(!bad[a]&&!bad[b]&&!bad[c]){
    free[id]=1;
    for(int u:{a,b,c}){if(known[u])member[id]=u;if(!cap[u])canShort[id]=1;}
   }
  }
  vector<int>covered(N),possible(N);int count=0;
  for(int a:axes)if(free[a])for(int b:axes)if(b>a&&free[b]){
   int c=group[F.sec(a,b)],d=group[F.sec(a,F.n[b])];
   if(c<=b||d<=b||!free[c]||!free[d])continue;
   array<int,4>ray{a,b,c,d};int k=0,mi=0,sm=0;
   for(int j:ray){k+=!!member[j];if(member[j])mi+=max[member[j]];sm+=canShort[j];}
   if(k>3||sm<3||(mi&&k>1))continue;
   vector<int>here;
   for(int j:ray)if(member[j])here.push_back(member[j]);
   bool conflict=false;for(auto &block:B){int nn=0;for(int u:block)nn+=find(here.begin(),here.end(),u)!=here.end();if(nn>1)conflict=true;}
   if(conflict)continue;
   bool valid=false;
   for(int ia=0;ia<4&&!valid;ia++){
    if(member[ray[ia]])continue;
    array<int,3>S{};int n=0;for(int i=0;i<4;i++)if(i!=ia)S[n++]=ray[i];
    for(int t:lifts[S[0]])if(!cap[t]&&(!member[S[0]]||t==member[S[0]]))
     for(int u:lifts[S[1]])if(!cap[u]&&(!member[S[1]]||u==member[S[1]]))
      for(int v:lifts[S[2]])if(!cap[v]&&(!member[S[2]]||v==member[S[2]])&&v!=F.sec(t,u)&&v!=F.sec(t,F.n[u]))valid=true;
   }
   if(!valid)continue;
   count++;for(int j:ray)covered[j]++;
  }
  Options C;C.n=count;C.lo=1000000;
  for(int y:K)C.lo=min(C.lo,covered[group[y]]);
  for(int y:axes){C.available+=!!covered[y];if(member[y]&&!covered[y])C.uncovered++;}
  return C;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;Field F;ifstream file(argv[1]),pivots(argv[2]);ofstream out(argv[3]);int at=-1,sh,root,word,index,s,r;array<int,20>x;array<array<int,4>,15>B;
 string line;
 while(getline(pivots,line)){
  // Each input line lists one representative and its admissible pivots.
  vector<int>v;int n=0;bool active=false;for(char a:line){if(a>='0'&&a<='9'){n=10*n+(a-'0');active=true;}else if(active){v.push_back(n);n=0;active=false;}}if(active)v.push_back(n);
  index=v.at(0);while(at<index){file>>root>>sh>>word;for(int&u:x)file>>u;for(auto &b:B)for(int&u:b)file>>u;at++;}
  if(v.size()==3)continue;set<int>K(x.begin(),x.end()),O;
  for(auto&b:B){K.insert(b.begin(),b.end());for(int j=0;j<4;j++)for(int k=0;k<j;k++){O.insert(F.sec(b[j],b[k]));O.insert(F.sec(b[j],F.n[b[k]]));}}
  for(int i=0;i<6;i++)for(int u:K)if(u!=x[i]){O.insert(F.sec(u,x[i]));O.insert(F.sec(u,F.n[x[i]]));}
  for(size_t p=3;p<v.size();p++){auto z=v[p];auto C=check(F,z,K,O,x,B);out<<index<<' '<<sh<<' '<<z<<' '<<C.n<<' '<<C.lo<<' '<<C.available<<' '<<C.uncovered<<'\n';}
 }
}
