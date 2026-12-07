#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=729;
int add[N][N],opp[N],ray[N];using Set=bitset<N>;
int sec(int a,int b){return ray[add[a][b]];}
int bits(int x){return __builtin_popcount((unsigned)x);}
struct Block{int labels=0,centers=0,edges=0;array<int,4> miss{};Set P,newShort;};
struct Board{
 array<int,15>x;array<int,4>H;array<array<int,4>,4>edge{};vector<Block>options;vector<int>act;int id;ofstream&output;uint64_t nodes=0,good=0;array<int,7>counts{};
 Board(int i,ofstream&out):id(i),output(out){}
 bool canAssign(int y,int mask,const vector<pair<int,int>>& demand){
   if(y==int(demand.size()))return true;
   auto [choices,n]=demand[y];choices&=mask;
   for(int s=choices;;s=(s-1)&choices){if(bits(s)==n&&canAssign(y+1,mask^s,demand))return true;if(!s)break;}return false;
 }
 bool completion(array<int,4> miss){
  vector<pair<int,int>>demand;int total=0,free=0;
  for(int j=0;j<4;j++)if(!miss[j])free|=1<<j;
  for(int y=0;y<15;y++)if(find(H.begin(),H.end(),y)==H.end()){
   int m=0,f=0;
   for(int k:act)if(options[k].labels>>y&1){m|=options[k].centers;f++;}
   if(f>3)return false;
   int repeated=0,can=0;
   for(int j=0;j<4;j++)if(!(m>>j&1)&&!(miss[j]>>y&1)){repeated++;if(!miss[j])can|=1<<j;}
   int need=max(0,repeated+f-3);
   if(need){if(need>bits(can))return false;total+=need;demand.push_back({can,need});}
  }
  return total<=bits(free)&&canAssign(0,free,demand);
 }
 bool allow(const Block&B,array<int,4>&miss){
  for(int i=0;i<4;i++){
   miss[i]|=B.miss[i];if(bits(miss[i])>1)return false;
   if((B.centers>>i&1)&&(B.labels&miss[i]))return false;
   for(int k:act)if((options[k].centers>>i&1)&&(options[k].labels&miss[i]))return false;
  }
  Set F;
  for(int k:act){
   const auto&A=options[k];Set common=A.P&B.P;
   if(common.count()>1)return false;
   if(common.none())continue;
   int v=common._Find_first();bool fixed=false;for(int j=0;j<15;j++)if((A.labels&B.labels)>>j&1)fixed=true;
   if(fixed)continue;
   // A shared unspecified point must be a possible fourth short of both planes.
   if(!A.newShort[v]||!B.newShort[v])return false;F[v]=true;
  }
  return F.count()<=1;
 }
 void dfs(int edges,array<int,4>miss){
  nodes++;if(edges==63){
   if(completion(miss)){good++;output<<id;for(int k:act)output<<' '<<options[k].labels;output<<'\n';}
   return;
  }
  int h=0,j=0;bool found=false;for(h=0;h<4&&!found;h++)for(j=h+1;j<4;j++)if(!(edges&edge[h][j])){found=true;break;}h--;
  int target=edge[h][j];
  auto cut=miss;cut[h]|=1<<H[j];cut[j]|=1<<H[h];
  if(bits(cut[h])<=1&&bits(cut[j])<=1)dfs(edges|target,cut);
  for(int i=0;i<(int)options.size();i++){
   const auto&B=options[i];if(!(B.edges&target)||(B.edges&edges))continue;
   cut=miss;if(!allow(B,cut))continue;act.push_back(i);dfs(edges|B.edges,cut);act.pop_back();
  }
 }
 void setup(){
  int idx=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)edge[i][j]=edge[j][i]=1<<idx++;
  Set excluded;for(int i=0;i<15;i++)for(int j=0;j<i;j++){excluded[sec(x[i],x[j])]=1;excluded[sec(x[i],opp[x[j]])]=1;}
  for(int m=1;m<(1<<15);m++){int n=bits(m);if(n<2||n>4)continue;Block B;B.labels=m;
   for(int i=0;i<4;i++)if(m>>H[i]&1)B.centers|=1<<i;
   if(bits(B.centers)<2)continue;
   for(int i=0;i<4;i++)if(B.centers>>i&1)for(int j=i+1;j<4;j++)if(B.centers>>j&1)B.edges|=edge[i][j];
   vector<int>v;for(int i=0;i<15;i++)if(m>>i&1)v.push_back(x[i]);
   for(int a:{0,v[0],opp[v[0]]})for(int b:{0,v[1],opp[v[1]]}){
    int d=add[a][b];if(n==2){if(d)B.P[ray[d]]=true;continue;}
    for(int c:{0,v[2],opp[v[2]]}){int q=add[c][d];if(q)B.P[ray[q]]=true;}
   }
   int in=0;for(int i=0;i<15;i++)if(B.P[x[i]])in|=1<<i;if(in!=m)continue;
   if(n==3){for(int a:{v[0],opp[v[0]]})for(int b:{v[1],opp[v[1]]}){
    int c=ray[add[add[a][b]][v[2]]];if(!excluded[c])B.newShort[c]=true;
   }if(B.newShort.none())continue;}
   bool ok=true;for(int i=0;i<4;i++)for(int y=0;y<15;y++)if(y!=H[i]&&(!((m>>H[i]&1)&&(m>>y&1)))){
    if(B.P[sec(x[H[i]],x[y])]||B.P[sec(x[H[i]],opp[x[y]])])B.miss[i]|=1<<y;
   }
   for(int i=0;i<4;i++)if(bits(B.miss[i])>1)ok=false;if(ok)options.push_back(B);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream data(argv[1]);ofstream output(argv[2]);
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)add[a][b]=(a%3+b%3)%3+3*add[a/3][b/3];
 for(int a=0;a<N;a++){opp[a]=add[a][a];ray[a]=min(a,opp[a]);}
 int id;while(data>>id){Board b(id,output);for(int &v:b.x){data>>v;v=ray[v];}for(int&v:b.H)data>>v;
 b.setup();b.dfs(0,{});cout<<id<<' '<<b.options.size()<<' '<<b.nodes<<' '<<b.good<<'\n';}
 return 0;
}
