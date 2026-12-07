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
int main(int argc,char**argv){
 if(argc!=4)return 2;
 Field F;ifstream data(argv[1]),selected(argv[2]);ofstream out(argv[3]);
 set<int> rows;int i;while(selected>>i)rows.insert(i);int index=0,root,shape,word;array<int,20>marks;array<array<int,4>,15>blocks;
 while(data>>root>>shape>>word){
  for(auto &a:marks)data>>a;for(auto &b:blocks)for(auto &v:b)data>>v;
  if(!rows.count(index++))continue;
  set<int>K(marks.begin(),marks.end()),O;array<unsigned char,N>forbid{};
  for(auto&b:blocks){K.insert(b.begin(),b.end());for(int j=0;j<4;j++)for(int k=0;k<j;k++){O.insert(F.sec(b[j],b[k]));O.insert(F.sec(b[j],F.n[b[k]]));}}
  for(int j=0;j<6;j++)for(int y:K)if(y!=marks[j]){O.insert(F.sec(marks[j],y));O.insert(F.sec(marks[j],F.n[y]));}
  for(int y:K){forbid[y]=1;for(int z:K)if(z<y){forbid[F.sec(y,z)]=1;forbid[F.sec(y,F.n[z])]=1;}}
  for(int t:O){if(K.count(t))abort();forbid[t]=1;for(int y:K){forbid[F.sec(y,t)]=1;forbid[F.sec(y,F.n[t])]=1;}}
  out<<index-1<<' '<<root<<' '<<shape;for(int z=1;z<N;z++)if(F.c[z]==z&&!forbid[z])out<<' '<<z;out<<'\n';
 }
}
