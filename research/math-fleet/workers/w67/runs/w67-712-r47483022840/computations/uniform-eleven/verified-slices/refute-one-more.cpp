// Independently refute one extra arc per published eleven-colour skeleton.
// A state only forbids directed arcs. Relax antiparallel constraints, maximize
// every row separately, and branch on a conflict of those exact row optima.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int n=11,lim=1<<n;
using Domains=array<int,n>;
int lo(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
struct RowCheck{
 int bad[n][n]{},goal=0; unsigned char mx[n][lim]{};unsigned short pick[n][lim]{};
 long long calls=0;
 RowCheck(const string &word,int target):goal(target){
  int pos=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   if(word.at(pos++)=='0')continue;
   bad[i][j]|=1<<k;bad[i][k]|=1<<j;
   bad[j][i]|=1<<k;bad[j][k]|=1<<i;
   bad[k][i]|=1<<j;bad[k][j]|=1<<i;
  }
  for(int i=0;i<n;i++)for(int s=1;s<lim;s++){
   if(s>>i&1)continue;
   int j=lo(s),t=s^(1<<j),u=t&~bad[i][j];
   bool take=mx[i][u]+1>mx[i][t]||(mx[i][u]+1==mx[i][t] && pc(bad[i][j])%2==0);
   mx[i][s]=take?mx[i][u]+1:mx[i][t];
   pick[i][s]=take?pick[i][u]|(1<<j):pick[i][t];
  }
 }
 bool possible(const Domains &d){
  ++calls;
  int total=0;for(int i=0;i<n;i++)total+=mx[i][d[i]];
  if(total<goal)return false;
  int p=-1,q=-1,best=-1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   if(!(pick[i][d[i]]>>j&1) || !(pick[j][d[j]]>>i&1))continue;
   int x=mx[i][d[i]]-mx[i][d[i]^(1<<j)],y=mx[j][d[j]]-mx[j][d[j]^(1<<i)];
   int priority=100*(x+y)+pc(bad[i][j]&d[i])+pc(bad[j][i]&d[j]);
   if(priority>best){best=priority;p=i;q=j;}
  }
  if(p<0)return true;
  Domains left=d;left[p]&=~(1<<q);
  if(possible(left))return true;
  Domains right=d;right[q]&=~(1<<p);
  return possible(right);
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream roster(argv[1]), rows(argv[2]);string group,word,line;
 int index,done=0,maxcase=0;long long total=0,worst=0;
 while(roster>>group>>index>>word){
  int ord,edges,origin,stab,a,score;string m,witness;long long main_nodes;
  if(!(rows>>ord>>edges>>origin>>m>>stab>>a>>score>>witness>>main_nodes)||ord!=done||origin!=index||word.size()!=165)return 3;
  RowCheck test(word,a+1);Domains d;for(int i=0;i<n;i++)d[i]=(lim-1)^(1<<i);
  if(test.possible(d))throw runtime_error("one more arc is feasible");
  total+=test.calls;if(test.calls>worst){worst=test.calls;maxcase=ord;}++done;
 }
 if(done!=2772)return 4;
 cout<<"{\"families\":"<<done<<",\"one_more_arc_feasible\":0,\"binary_nodes\":"<<total<<",\"heaviest_family\":"<<maxcase<<",\"heaviest_nodes\":"<<worst<<"}\n";
}
