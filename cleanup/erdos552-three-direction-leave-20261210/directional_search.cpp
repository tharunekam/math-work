#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
int q,n; vector<int> f; vector<U> used; vector<int> countz; unsigned long long nodes=0, solutions=0, trials=0; bool first=false;
int absmod(int x){ x%=q;if(x<0)x+=q;return min(x,q-x); }
int mod(int x){x%=q;return x<0?x+q:x;}
bool feasible(int i,int v){
  ++trials;
  U local[64]={}; int extra[64]={};
  for(int j=1;j<=n;++j)if(f[j]>=0){
    int z=absmod(v-f[j]); if(!z || countz[z]+(++extra[z])>(n-1)/2)return false;
    int a=absmod(i-j), b=absmod(i+j); U mask=U(1)<<z;
    if(a==z||b==z||((used[a]|local[a]|used[b]|local[b])&mask))return false;
    local[a]|=mask;local[b]|=mask;
  }
  return true;
}
void change(int i,int v,bool add){for(int j=1;j<=n;++j)if(j!=i&&f[j]>=0){int z=absmod(v-f[j]);U mask=U(1)<<z;int a=absmod(i-j),b=absmod(i+j);used[a]^=mask;used[b]^=mask;countz[z]+=add?1:-1;}}
void verify(){
  vector<int> F(q);for(int i=1;i<q;i++)F[i]=f[absmod(i)];
  vector<int> seen(q);for(int i=1;i<q;i++)++seen[mod(i+F[i])];
  int miss=-1;for(int i=0;i<q;i++){assert(seen[i]<=1);if(!seen[i]){assert(miss<0);miss=i;}}assert(miss>=0);
  for(int i=1;i<q;i++)F[i]=mod(F[i]-miss);
  for(int s:{-1,1}){fill(seen.begin(),seen.end(),0);for(int i=0;i<q;i++)++seen[mod(i+s*F[i])];for(int a:seen)assert(a==1);}
  for(int r=1;r<q;r++){fill(seen.begin(),seen.end(),0);for(int x=1;x<q;x++)if(x!=r)++seen[mod(F[x]-F[mod(x-r)])];for(int z=0;z<q;z++)assert(seen[z]==(z!=r&&z!=q-r));}
  cout<<"solution";for(int i=1;i<=n;i++)cout<<" "<<F[i];cout<<"\n";
}
void dfs(int rem){++nodes;if(!rem){++solutions;verify();return;} int bi=-1;vector<int> best;for(int i=1;i<=n;++i)if(f[i]<0){vector<int> d;for(int v=0;v<q;v++){if(i==2&&v>n)continue;if(feasible(i,v))d.push_back(v);}if(d.empty())return;if(bi<0||d.size()<best.size()){bi=i;best=move(d);if(best.size()==1)break;}}
 for(int v:best){change(bi,v,true);f[bi]=v;dfs(rem-1);f[bi]=-1;change(bi,v,false);if(first&&solutions)return;}}
int main(int argc,char**argv){q=atoi(argv[1]);n=(q-1)/2;assert(q>=3&&q<=127&&q%4==3);for(int i=2;i*i<=q;i++)assert(q%i);f.assign(n+1,-1);used.assign(n+1,0);countz.assign(n+1,0);f[1]=0;dfs(n-1);cout<<"q="<<q<<" nodes="<<nodes<<" trials="<<trials<<" solutions_up_to_sign="<<solutions<<"\n";}
