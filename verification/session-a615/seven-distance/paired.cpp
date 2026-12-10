// E64 H2. Pairs at distance seven. Standalone numerical exploration.
// sess-20261210-0059-a615
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <map>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
using W=unsigned long long;
using Row=array<W,35>;
using Perm=array<int,6>;
int pop(W x){return __builtin_popcountll(x);}
int take(W&x){int i=__builtin_ctzll(x); x&=x-1;return i;}
W bit(int j){return 1ULL<<j;}
W hop(W x,const Row &r){W a=0;while(x)a|=r[take(x)];return a;}
struct Case {
  array<Row,2> a{};
  W seen(int s,int x)const{
    W t=a[s][x];for(int i=0;i<3;i++)t|=hop(hop(t,a[1-s]),a[s]);
    return t;
  }
  void flip(int s,int i,int j){a[s][i]^=bit(j);a[1-s][j]^=bit(i);}
  void add(int s,int i,int j){assert(!(seen(s,i)&bit(j)));flip(s,i,j);}
};
long long nodes=0,total=0,completed=0,high=0,limit=0,leaves=0;bool abortNow=false,argcVerbose=false;
void solve(Case &c){
 if(limit&&nodes>=limit){abortNow=true;return;}++nodes;
 W room[2]={};
 for(int s:{0,1})for(int i=10;i<35;i++)if(pop(c.a[s][i])<3)room[s]|=bit(i);
 if(!room[0]&&!room[1]){++completed;return;}
 int best=100,S=-1,X=-1; W cand=0;
 for(int s:{0,1})for(W vs=room[s];vs;){
   int x=take(vs);W w=room[1-s]&~c.seen(s,x);
   int missing=3-pop(c.a[s][x]), cnt=pop(w);
   if(cnt<missing){++leaves;return;}
   if(cnt-missing<best||(cnt-missing==best&&cnt<pop(cand))){
     S=s;X=x;cand=w;best=cnt-missing;
   }
 }
 assert(S>=0);
 int need=3-pop(c.a[S][X]);
 while(cand&&!abortNow){
   int i=take(cand);c.flip(S,X,i);
   if(need==1)solve(c);
   else for(W rest=cand;rest;){
     int j=take(rest);c.flip(S,X,j);
     if(need==2)solve(c);
     else for(W last=rest;last;){
       int k=take(last);c.flip(S,X,k);solve(c);c.flip(S,X,k);
     }
     c.flip(S,X,j);
   }
   c.flip(S,X,i);
 }
}
vector<Perm> perms; set<W> orbits;int countAll=0;int aborted=0;int bins[4]={};long long cost[4]={};
W row[6],col[6];
void visit(int left){
 ++countAll;
 W mask=0;
 for(int i=0;i<6;i++)mask|=row[i]<<(6*i);
 if(orbits.count(mask))return;
 for(int tr:{0,1})for(auto&p:perms)for(auto&q:perms){
   W x=0;
   for(int i=0;i<6;i++)for(W w=tr?col[i]:row[i];w;)x|=bit(6*p[i]+q[take(w)]);
   orbits.insert(x);
 }
 int mat[3][3]={};
 Case c;int t[2][6]={};
 for(int s:{0,1}){
   for(int k=0;k<3;k++)c.add(s,0,1+k);
   for(int k=0;k<6;k++)c.add(1-s,1+k/2,4+k);
   for(int k=0;k<12;k++)c.add(s,4+k/2,10+k);
 }
 for(int i=0;i<6;i++)for(W w=row[i];w;){
   int j=take(w);
   mat[i/2][j/2]++;
   c.add(1,10+2*i+t[0][i]++,10+2*j+t[1][j]++);
 }
 int zero=0;
 for(auto&r:mat)for(int x:r)zero+=(x==0);
 for(int s:{0,1}){
   int n=22;
   for(int u=10;u<22;u++)while(pop(c.a[1-s][u])<3)c.add(1-s,u,n++);
   assert(n==35-left);
 }
 nodes=0;abortNow=false;
 solve(c);if(argcVerbose)printf("seed %09llx cost %lld\n",mask,nodes);
 total+=nodes; high=max(high,nodes); bins[zero]++;cost[zero]+=nodes;
 if(abortNow)++aborted;
 if(abortNow)printf("exceeded limit for %llx\n",mask);
}
void enumerate(int i,int left,int todo){
 if(i==6){if(todo==0)visit(left);return;}
 // If a leaf is unmatched, move its parent to index 0 on both sides.
 for(W w=1;w<64;w++)if(pop(w)==2-(left==0&&i==0)&&!(w&(w>>1)&21)){
   bool ok=true;
   for(W r=w;r;){
     int j=take(r);
     if(pop(col[j])>=2-(left==0&&j==0)||(col[j]&bit(i^1))){ok=false;break;}
   }
   if(!ok)continue;
   row[i]=w;for(W r=w;r;)col[take(r)]|=bit(i);
   enumerate(i+1,left,todo-pop(w));
   for(W r=w;r;)col[take(r)]^=bit(i);
 }
}
int main(int argc,char**argv){
 if(argc>1)limit=atoll(argv[1]);argcVerbose=argc>2;
 Perm p={0,1,2,3,4,5};
 do{if((p[0]^p[1])==1&&(p[2]^p[3])==1&&(p[4]^p[5])==1)perms.push_back(p);}
 while(next_permutation(p.begin(),p.end()));
 for(int l:{1,0}){
   enumerate(0,l,11+l);
   printf("overlap=%d graphs=%d states=%lld largest=%lld complete=%lld leaves=%lld\n",11+l,countAll,total,high,completed,leaves);
   for(int i=0;i<4;i++){printf("zero %d: %d seeds, %lld states\n",i,bins[i],cost[i]);bins[i]=0;cost[i]=0;}
   if(aborted||completed)return 1;
   countAll=total=high=completed=leaves=0;
 }
}
