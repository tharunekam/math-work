// E64 H2. Pairs with a unique five-edge path. Standalone numerical exploration.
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

using List=array<int,70>;
int B[3][35]={{3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21},{6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11},{6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14}};
int C[3][35]={{5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31},{1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18},{1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30}};
struct Dist{
  int d[70][70]={},sig[70]={};
  void calc(const Case&c){
    for(int i=0;i<70;i++){
     List q={i};int n=1;fill(d[i],d[i]+70,1000);d[i][i]=0;
     for(int h=0;h<n;h++){
      int j=q[h],s=j/35;
      for(W w=c.a[s][j%35];w;){
        int k=take(w)+35*(1-s);
        if(d[i][k]==1000)d[i][k]=d[i][j]+1,q[n++]=k;
      }
     }assert(n==70);
    }
    for(int i=0;i<70;i++)for(int j=0;j<70;j++)if(d[i][j]%2==1){
      int count=0;
      for(W w=c.a[j/35][j%35];w;)count+=d[i][take(w)+35*(i/35)]==6;
      sig[i]+=count*count;
    }
  }
};
bool iso(const Dist&g,const Dist&h,int flip,List&order,List&m,List&used,int n){
 if(n==70)return true;
 int at=-1,best=100;W domain=0;
 for(int ii=n;ii<70;ii++){
   int v=order[ii],side=(v/35)^flip;
   W w=0;
   for(int u=35*side;u<35*(1+side);u++)if(!used[u]&&g.sig[v]==h.sig[u]){
     bool good=true;
     for(int j=n-1;j>=0;j--)if(g.d[v][order[j]]!=h.d[u][m[order[j]]]){good=false;break;}
     if(good)w|=bit(u%35);
   }
   if(!w)return false;
   if(pop(w)<best)best=pop(w),at=ii,domain=w;
   if(best==1)break;
 }
 swap(order[at],order[n]);int v=order[n];
 while(domain){
   int u=take(domain)+35*((v/35)^flip);
   used[u]=1;m[v]=u;
   if(iso(g,h,flip,order,m,used,n+1))return true;
   used[u]=0;
 }
 swap(order[at],order[n]);return false;
}
Dist models[3];Case canonical[3];int matched[3][2];int hasFive=0;
void initialize(){
 for(int k=0;k<3;k++){
  for(int i=0;i<35;i++)for(int j:{i,B[k][i],C[k][i]})canonical[k].add(0,i,j);
  models[k].calc(canonical[k]);
 }
}
void positive(const Case&c){
 Dist g;g.calc(c);bool ok=false;
 for(int i=0;i<70;i++){
  bool f=true;int count=0;
  for(int j=0;j<70;j++)if(g.d[i][j]==6){
   ++count;
   for(int k=0;k<70;k++)if(g.d[i][k]==6&&k!=j&&g.d[j][k]!=6)f=false;
  }
  assert(count==4);if(f)ok=true;
 }
 if(ok)++hasFive;else abort();
 for(int k=0;k<3;k++)for(int s:{0,1}){
   List order{},m{},used{};
   for(int i=0;i<70;i++)order[i]=i;
   if(!iso(g,models[k],s,order,m,used,0))continue;
   set<int> labels(m.begin(),m.end());assert(labels.size()==70);
   for(int i=0;i<35;i++)for(int j=0;j<35;j++){
    assert(m[i]/35==s&&m[35+j]/35==1-s);
    assert(bool(c.a[0][i]&bit(j))==bool(canonical[k].a[s][m[i]%35]&bit(m[35+j]%35)));
   }
   matched[k][s]++;return;
 }
 abort();
}

long long nodes=0,total=0,completed=0,high=0,limit=0,leaves=0;bool abortNow=false,argcVerbose=false;
void solve(Case &c){
 if(limit&&nodes>=limit){abortNow=true;return;}++nodes;
 W room[2]={};
 for(int s:{0,1})for(int i=10;i<35;i++)if(pop(c.a[s][i])<3)room[s]|=bit(i);
 if(!room[0]&&!room[1]){positive(c);++completed;return;}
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
void visit(int delta){
 ++countAll;
 W mask=0;
 for(int i=1;i<6;i++)mask|=row[i]<<(6*i);
 if(orbits.count(mask))return;
 for(int tr:{0,1})for(auto&p:perms)for(auto&q:perms){
   W x=0;
   for(int i=1;i<6;i++)for(W w=tr?col[i]:row[i];w;)x|=bit(6*p[i]+q[take(w)]);
   orbits.insert(x);
 }
 int mat[3][3]={};
 Case c;int t[2][6]={};
 for(int s:{0,1}){
   for(int k=0;k<3;k++)c.add(s,0,1+k);
   for(int k=0;k<6;k++)c.add(1-s,1+k/2,4+k);
   for(int k=1;k<12;k++)c.add(s,4+k/2,10+k);
 }
 c.add(0,4,4);
 for(int i=1;i<6;i++)for(W w=row[i];w;){
   int j=take(w);
   mat[i/2][j/2]++;
   c.add(1,10+2*i+t[0][i]++,10+2*j+t[1][j]++);
 }
 int zero=0;
 for(int s:{0,1}){
   int n=22;
   for(int u=11;u<22;u++)while(pop(c.a[1-s][u])<3){
     c.add(1-s,u,n==35?10:n);n++;
   }
   assert(n==34+delta);
 }
 nodes=0;abortNow=false;long long before=completed;
 solve(c);if(argcVerbose||completed>before)printf("delta %d seed %09llx cost %lld leaves %lld\n",delta,mask,nodes,completed-before);
 total+=nodes; high=max(high,nodes); bins[zero]++;cost[zero]+=nodes;
 if(abortNow)++aborted;
}
void enumerate(int i,int delta,int todo){
 if(i==6){if(todo==0)visit(delta);return;}
 for(W w=0;w<64;w+=2)if(pop(w)<=2&&!(w&(w>>1)&21)&&!(i==1&&(w&2))){
   if(todo<pop(w)||todo-pop(w)>2*(5-i))continue;
   bool ok=true;
   for(W r=w;r;){
     int j=take(r);
     if(pop(col[j])>=2||(col[j]&bit(i^1))){ok=false;break;}
   }
   if(!ok)continue;
   row[i]=w;for(W r=w;r;)col[take(r)]|=bit(i);
   enumerate(i+1,delta,todo-pop(w));
   for(W r=w;r;)col[take(r)]^=bit(i);
 }
}
int main(int argc,char**argv){
 initialize();
 if(argc>1)limit=atoll(argv[1]);argcVerbose=argc>2;
 Perm p={0,1,2,3,4,5};
 do{if(p[0]==0&&p[1]==1&&(p[2]^p[3])==1&&(p[4]^p[5])==1)perms.push_back(p);}
 while(next_permutation(p.begin(),p.end()));
 for(int d:{0,1,2}){
   enumerate(1,d,10-d);
   printf("delta=%d graphs=%d orbits=%d states=%lld largest=%lld complete=%lld leaves=%lld aborted=%d\n",d,countAll,bins[0],total,high,completed,leaves,aborted);fflush(stdout);
   countAll=total=high=completed=leaves=aborted=bins[0]=0;
 }
 for(int k=0;k<3;k++)printf("Model %d forward=%d reverse=%d\n",k,matched[k][0],matched[k][1]);
 printf("Full five-clique witnesses: %d\n",hasFive);
}
