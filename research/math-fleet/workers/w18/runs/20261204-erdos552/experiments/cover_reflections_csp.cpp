// Exact normalized reflection-cover CSP. No random pruning or unproved rules.
// Each four-set has three opposite-edge sums, required to be pairwise distinct.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
struct Constraint { array<int,4> e; };
int q,E; vector<vector<int>> edgeId, incident;
vector<Constraint> constraints;
vector<int> values, solution;
vector<uint32_t> domain;
vector<pair<int,uint32_t>> trail;
uint64_t nodes=0, attempts=0, nodeLimit;
double secondsLimit;
Clock::time_point started;
bool stopped=false;
string stopReason;
int mod(int x){x%=q;return x<0?x+q:x;}
double elapsed(){return chrono::duration<double>(Clock::now()-started).count();}
void rollback(size_t n){while(trail.size()>n){auto[e,d]=trail.back();trail.pop_back();domain[e]=d;}}
bool assignValue(int e,int x){
  if(!(domain[e]&(1u<<x)))return false;
  values[e]=x;
  trail.emplace_back(e,domain[e]);domain[e]=1u<<x;
  for(int ci:incident[e]){
    auto const&c=constraints[ci];int count=0,sum=0,last=-1,sign=0;
    for(int j=0;j<4;++j){int v=values[c.e[j]],s=j<2?1:-1;
      if(v<0){last=c.e[j];sign=s;}else{++count;sum+=s*v;}}
    if(count==4){if(mod(sum)==0)return false;}
    else if(count==3){uint32_t bit=1u<<mod(-sum*sign);
      if(domain[last]&bit){trail.emplace_back(last,domain[last]);domain[last]&=~bit;
        if(domain[last]==0)return false;}}
  }
  return true;
}
bool dfs(){
  ++nodes;
  if(nodes>=nodeLimit){stopped=true;stopReason="NODE_LIMIT";return false;}
  if((nodes&1023u)==0 && elapsed()>=secondsLimit){stopped=true;stopReason="TIME_LIMIT";return false;}
  int best=-1,bits=100;
  for(int e=0;e<E;++e)if(values[e]<0){int n=popcount(domain[e]);
    if(n==0)return false;
    if(n<bits){best=e;bits=n;}}
  if(best<0){solution=values;return true;}
  uint32_t options=domain[best];
  while(options){int x=countr_zero(options);options&=options-1;++attempts;
    size_t checkpoint=trail.size();
    if(assignValue(best,x) && dfs())return true;
    values[best]=-1;rollback(checkpoint);
    if(stopped)return false;
  }
  return false;
}
int main(int argc,char**argv){
  if(argc!=4){cerr<<"usage: cover_reflections_csp q seconds node_limit\n";return 2;}
  q=stoi(argv[1]);secondsLimit=stod(argv[2]);nodeLimit=stoull(argv[3]);
  if(q<3||q>30)return 2;
  edgeId.assign(q,vector<int>(q,-1));E=0;
  for(int i=0;i<q;++i)for(int j=i+1;j<q;++j)edgeId[i][j]=edgeId[j][i]=E++;
  incident.resize(E);
  auto add=[&](int a,int b,int c,int d){
    int ci=constraints.size();constraints.push_back({{a,b,c,d}});
    for(int e:{a,b,c,d})incident[e].push_back(ci);};
  for(int a=0;a<q;++a)for(int b=a+1;b<q;++b)for(int c=b+1;c<q;++c)for(int d=c+1;d<q;++d){
    int ab=edgeId[a][b],ac=edgeId[a][c],ad=edgeId[a][d];
    int bc=edgeId[b][c],bd=edgeId[b][d],cd=edgeId[c][d];
    add(ab,cd,ac,bd);add(ab,cd,ad,bc);add(ac,bd,ad,bc);
  }
  started=Clock::now();int patterns=0;bool found=false;
  for(int missing1=1;missing1<q && !found && !stopped;++missing1)
    for(int missing2=missing1+1;missing2<q && !found && !stopped;++missing2){
      ++patterns;values.assign(E,-1);domain.assign(E,(1u<<q)-1);trail.clear();
      bool okay=true;
      for(int j=1;j<q;++j)if(!assignValue(edgeId[0][j],0)){okay=false;break;}
      int j=2;
      for(int x=0;x<q && okay;++x)if(x!=missing1 && x!=missing2)
        if(!assignValue(edgeId[1][j++],x))okay=false;
      if(okay)found=dfs();
      if(elapsed()>=secondsLimit && !found){stopped=true;stopReason="TIME_LIMIT";}
    }
  cout<<"{\"q\":"<<q<<",\"found\":"<<(found?"true":"false")
      <<",\"exhaustive\":"<<(!found&&!stopped?"true":"false")
      <<",\"status\":\""<<(found?"WITNESS":stopped?stopReason:"EXHAUSTED")
      <<"\",\"nodes\":"<<nodes<<",\"value_attempts\":"<<attempts
      <<",\"row_patterns\":"<<patterns<<",\"total_row_patterns\":"<<(q-1)*(q-2)/2
      <<",\"seconds\":"<<elapsed();
  if(found){cout<<",\"matrix\":[";
    for(int i=0;i<q;++i){if(i)cout<<',';cout<<'[';
      for(int j=0;j<q;++j){if(j)cout<<',';if(i==j)cout<<"null";else cout<<solution[edgeId[i][j]];}
      cout<<']';}cout<<']';}
  cout<<"}\n";
}
