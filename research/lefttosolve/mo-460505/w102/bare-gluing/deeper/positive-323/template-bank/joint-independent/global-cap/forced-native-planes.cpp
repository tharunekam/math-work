// Root a noncollinear triangle on each newly inferred signed block, up to translation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187;
int16_t A[N][N],O[N],R[N],D[N],initial[N],fiber[N],Bose[N][9];
int add(int x,int y){return A[x][y];}
int sub(int x,int y){return A[x][O[y]];}
int third(int x,int y){int t=D[R[sub(x,y)]];return t<0?-1:sub(t,add(x,y));}
array<int,3> arms(int d,int t){return {R[d],R[add(d,t)],R[sub(d,t)]};}
array<int,28> hull;int hullSize,mark[N],stamp=0;
vector<int> touched;int np[810],first[810][4];int bad[5];
void insist(bool b,const char* why){if(!b)throw runtime_error(why);}
int search(int d,int t,int x){
 ++stamp;hullSize=0;
 auto insert=[&](int p){if(mark[p]!=stamp){mark[p]=stamp;hull[hullSize++]=p;}};
 insert(0);insert(d);insert(x);
 bool closed=true;
 for(int j=0;j<hullSize;j++)for(int i=0;i<j;i++){
  int z=third(hull[i],hull[j]);if(z<0){closed=false;continue;}
  insert(z);if(hullSize==28)return 1;
 }
 if(closed&&hullSize<27)return 2;
 // Each of 81 native cosets and 729 Bose translates is a previously fixed 27-point plane.
 for(int b:touched)np[b]=0;
 touched.clear();
 for(int j=0;j<hullSize;j++){
  int y=hull[j],ids[10]={fiber[y]};for(int q=0;q<9;q++)ids[1+q]=Bose[y][q];
  for(int b:ids){if(!np[b])touched.push_back(b);if(np[b]<4)first[b][np[b]]=y;np[b]++;}
 }
 for(int b:touched){
  int n=np[b];if(n<3||n==hullSize)continue;
  int i=first[b][0],j=first[b][1],k=first[b][2],z=third(i,j);
  insist(z>=0,"unknown line in fixed plane");
  if(k==z){if(n==3)continue;k=first[b][3];}
  for(int m=0;m<hullSize;m++){int y=hull[m];bool same=b<81?fiber[y]==b:find(Bose[y],Bose[y]+9,b)!=Bose[y]+9;
   if(!same){bad[0]=b;bad[1]=i;bad[2]=j;bad[3]=k;bad[4]=y;return b<81?3:4;}}
  throw runtime_error("missing different coset");
 }
 return 0;
}
int main(int argc,char** argv){
 insist(argc==3,"Usage: forced-native-planes input.txt results.txt");
 ifstream in(argv[1]);ofstream out(argv[2]);insist(in.good()&&out.good(),"unreadable input/output");
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=3*A[x/3][y/3]+(x+y)%3;
 for(int x=0;x<N;x++){O[x]=add(x,x);R[x]=min(x,int(O[x]));}
 int bose[27],bc[N]={};for(int& p:bose)in>>p;
 for(int sh=0;sh<N;sh+=3)for(int y:bose){int x=add(sh,y);insist(bc[x]<9,"repeated Bose coset");Bose[x][bc[x]++]=81+sh/3;}
 for(int k:bc)insist(k==9,"Bose membership count");
 fill(initial,initial+N,-1);int size;in>>size;for(int i=0;i<size;i++){int d,s;in>>d>>s;initial[d]=s;}
 int cases;in>>cases;insist(cases==830,"wrong forced input census");
 for(int i=0;i<cases;i++){
  int sid,id,count,m;in>>sid>>id>>count>>m;vector<int> W{0},dirs;
  for(int j=0;j<13;j++){int r;in>>r;dirs.push_back(r);W.push_back(r);W.push_back(O[r]);}
  fill(fiber,fiber+N,-1);int z=0;for(int x=0;x<N;x++)if(fiber[x]<0){for(int a:W){int q=add(x,a);insist(fiber[q]<0,"bad vector cosets");fiber[q]=z;}z++;}
  insist(z==81,"vector plane count");copy(initial,initial+N,D);
  for(int j=0;j<count;j++){int d,t;in>>d>>t;D[d]=t;}
  vector<pair<int,int>> extra;
  for(int j=0;j<m;j++){int d,t;in>>d>>t;for(int a:arms(d,t)){insist(D[a]<0||D[a]==t,"conflicting extra line");D[a]=t;}extra.push_back({d,t});}
  int trials=0,code=0,rootD=-1,rootT=-1,rootX=-1;
  for(auto [d,t]:extra){if(code)break;for(int x=1;x<N;x++){
    if(x==d||x==sub(t,d))continue;
    trials++;rootD=d;rootT=t;rootX=x;code=search(d,t,x);if(code)break;
  }}
  out<<sid<<' '<<id<<' '<<trials<<' '<<code;
  if(code){out<<' '<<rootD<<' '<<rootT<<' '<<rootX<<' '<<hullSize;for(int j=0;j<hullSize;j++)out<<' '<<hull[j];if(code>=3)for(int b:bad)out<<' '<<b;}
  out<<'\n';if(!(i%32))out.flush();
 }
 insist(!in.fail(),"input truncated");return !out;
}
