// Look for three-level triangle obstructions near the known four-level one.
// Every rejected candidate must be independently rechecked/translated before
// making ANY inference about ordinal copies. Search is on static letter runs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Triple=array<int,3>;
struct Solver {
  int L,K,B,goal,stamp=0,visited=0;
  vector<int> memo, mark, p;
  vector<array<int,12>> tr[3];
  Solver(int n,int k):L(n),K(k),B(2*n+1),goal(B*B*B-1),memo(B*B*B),mark(B*B*B),p(n){}
  int pair(int c,int lo,int hi,int o,int h) const {
    if(o!=lo&&o!=hi)return c;
    int role=o==hi;
    if(!c&&role)return -1;
    int r=c?(c-1)/2:0;
    bool old=c && (role==r%2),good=c && (c-1)%2;
    if(c&&!old){if(!good||++r==L)return -1;}
    if(h>p[r])return -1;
    return 1+2*r+(h==p[r]||(old&&good));
  }
  bool dfs(int key){
    if(key==goal)return true;
    if(mark[key]==stamp)return memo[key];
    ++visited; mark[key]=stamp;
    int a=key/(B*B),b=(key/B)%B,c=key%B;
    array<int,12> succ{}; int n=0;
    for(int z=0;z<3*K;z++){
      int aa=tr[0][a][z],bb=tr[1][b][z],cc=tr[2][c][z];
      if(aa<0||bb<0||cc<0)continue;
      int s=(aa*B+bb)*B+cc; if(s<=key)continue; // only self-loops can be nonincreasing
      succ[n++]=s;
    }
    sort(succ.begin(),succ.begin()+n,greater<int>());
    int last=-1;
    for(int i=0;i<n;i++)if(succ[i]!=last){last=succ[i];if(dfs(last))return memo[key]=true;}
    return memo[key]=false;
  }
  bool test(const vector<int>& pat){
    p=pat;++stamp;visited=0;
    const Triple lo={0,0,1},hi={1,2,2};
    for(int i=0;i<3;i++){
      tr[i].resize(B);
      for(int c=0;c<B;c++)for(int z=0;z<3*K;z++)
        tr[i][c][z]=pair(c,lo[i],hi[i],z/K,z%K+1);
    }
    return dfs(0);
  }
};
int main(){
  const vector<int> p={4,4,1,1,1,1,3,2,1,2,4,2,1,2,3,1,1,1,1,4,4};
  Solver four(p.size(),4),three(p.size(),3);
  if(four.test(p)){fprintf(stderr,"four calibration failed\n");return 1;}
  if(!Solver(9,3).test({3,3,1,3,2,3,1,3,3})){fprintf(stderr,"three calibration failed\n");return 1;}
  set<vector<int>> patterns;
  for(int joined=1;joined<=3;joined++){
    auto q=p;for(int&x:q)x-=(x>joined);
    patterns.insert(q);
    for(int i=2;i<(int)q.size()-2;i++)for(int x=1;x<=3;x++){
      auto r=q;r[i]=x;patterns.insert(r);
      for(int j=i+1;j<(int)q.size()-2;j++)for(int y=1;y<=3;y++){
        auto u=r;u[j]=y;patterns.insert(u);
      }
    }
  }
  uint64_t tested=0,fails=0,maxv=0;
  for(auto &p:patterns){
    bool ok=three.test(p);tested++;maxv=max(maxv,(uint64_t)three.visited);
    if(!ok){fails++;for(int h:p)printf("%d",h);printf("\n");}
  }
  printf("three levels, all distinct radius-two variants of three adjacent-level collapses, fixed extreme runs: tested=%llu no_triangle=%llu max_visited=%llu\n",(unsigned long long)tested,(unsigned long long)fails,(unsigned long long)maxv);
}
