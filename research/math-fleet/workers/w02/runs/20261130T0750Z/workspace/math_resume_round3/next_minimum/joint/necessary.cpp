#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
int adj[22],cls[5],col[22],used,found;
vector<vector<int>> maskby(600),checks(22);
vector<int> selected;
bool alive(int m){for(int c:cls)if (!(m&c))return true;return false;}
bool descend(int left,int used){
 if(!left)return true;
 int bi=-1,score=-1;
 for(int i=0;i<22;i++)if(left&(1<<i)){
  int s=0;for(int q=0;q<used;q++)s+=!!(adj[i]&cls[q]);
  s=s*100+__builtin_popcount(adj[i]&left);
  if(s>score){score=s;bi=i;}
 }
 for(int c=0;c<min(5,used+1);c++)if(!(adj[bi]&cls[c])){
  col[bi]=c;cls[c]|=1<<bi;
  bool ok=true;if(max(used,c+1)==5)for(int m:checks[bi])if(!alive(m)){ok=false;break;}
  if(ok&&descend(left^(1<<bi),max(used,c+1)))return true;
  cls[c]^=1<<bi;
 }
 return false;
}
int main(){
 for(int&i:adj)cin>>i;
 for(auto&r:maskby){int n;cin>>n;r.resize(n);for(int&m:r)cin>>m;}
 while(true){
  vector<int> ids;for(int i:selected)for(int m:maskby[i])ids.push_back(m);
  sort(ids.begin(),ids.end(),[](int x,int y){return __builtin_popcount(x)>__builtin_popcount(y);});
  vector<int> maximal;for(int m:ids)if(none_of(maximal.begin(),maximal.end(),[&](int n){return (m&~n)==0;}))maximal.push_back(m);
  for(auto&r:checks)r.clear();for(int m:maximal)for(int v=0;v<22;v++)if(m&(1<<v))checks[v].push_back(m);
  fill(cls,cls+5,0);
  if(!descend((1<<22)-1,0)){cout<<"IMPOSSIBLE "<<selected.size()<<endl;for(int i:selected)cout<<i<<" ";cout<<endl;return 0;}
  int most=0,best=-1;for(int i=0;i<600;i++){int k=0;for(int m:maskby[i])k+=!alive(m);if(k>most){most=k;best=i;}}
  if(best<0){cout<<"SURVIVOR "<<selected.size()<<endl;for(int c:col)cout<<c;cout<<endl;return 0;}
  selected.push_back(best);
 }
}
