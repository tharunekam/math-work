#include <algorithm>
#include <chrono>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
struct Row { vector<int> c; };
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  int m,n,secs,seed;cin>>m>>n>>secs>>seed;
  vector<Row> rows(n);vector<vector<int>> options(m);
  for(int r=0;r<n;r++){int cnt;cin>>cnt;rows[r].c.resize(cnt);for(int&c:rows[r].c){cin>>c;options[c].push_back(r);}}
  for(auto &v:options) if(v.empty()){cout<<"UNSAT 0 0\n";return 0;}
  mt19937 rng(seed);auto deadline=Clock::now()+chrono::seconds(secs);
  vector<int> owner(m,-1),weight(m,1),bestrows;
  unsigned long long iter=0;int best=m,stale=0,uncovered=m;
  vector<int> freecols(m),pos(m);iota(freecols.begin(),freecols.end(),0);iota(pos.begin(),pos.end(),0);
  auto mark=[&](int c,int val){int prev=owner[c];owner[c]=val;
    if(prev<0 && val>=0){int other=freecols.back(),index=pos[c];freecols[index]=other;pos[other]=index;freecols.pop_back();uncovered--;}
    else if(prev>=0 && val<0){pos[c]=freecols.size();freecols.push_back(c);uncovered++;}};
  auto take=[&](int r){vector<int> removed;for(int c:rows[r].c)if(owner[c]>=0 && find(removed.begin(),removed.end(),owner[c])==removed.end())removed.push_back(owner[c]);
    for(int q:removed)for(int c:rows[q].c)mark(c,-1);
    for(int c:rows[r].c)mark(c,r);};
  vector<int> stamp(n,-1);int t=0;
  while(Clock::now()<deadline){
    if(uncovered<best){best=uncovered;bestrows=owner;stale=0;if(!best)break;}
    stale++;iter++;
    if(stale%1500==0){for(int c:freecols)weight[c]+=2;if(stale%15000==0){for(auto&w:weight)w=(w+1)/2;
      if((rng()&3)==0){for(int c=0;c<m;c++)if(owner[c]>=0)mark(c,-1);}}}
    int focus=freecols[rng()%uncovered];
    if(rng()%3==0)for(int j=0;j<4;j++){int d=freecols[rng()%uncovered];if(options[d].size()<options[focus].size())focus=d;}
    auto &choices=options[focus]; int chosen=-1; double tops=-1e100;
    const int k=min<int>(choices.size(),rng()%5==0?60:23);
    const bool noise=rng()%9==0;
    for(int j=0;j<k;j++){
      int q=choices[k==(int)choices.size()?j:rng()%choices.size()];double g=0;t++;
      for(int c:rows[q].c)g+=weight[c];
      for(int c:rows[q].c){int b=owner[c];if(b>=0 && stamp[b]!=t){stamp[b]=t;
        for(int d:rows[b].c)g-=weight[d];}}
      g+=(rng()%10000)*0.0001*(noise?30:2.5);
      if(g>tops){tops=g;chosen=q;}
    }
    take(chosen);
  }
  cout<<(best?"UNKNOWN":"SAT")<<" "<<iter<<" "<<best<<"\n";
  if(!best){sort(bestrows.begin(),bestrows.end());bestrows.erase(unique(bestrows.begin(),bestrows.end()),bestrows.end());for(int r:bestrows)cout<<r<<" ";cout<<"\n";}
}
