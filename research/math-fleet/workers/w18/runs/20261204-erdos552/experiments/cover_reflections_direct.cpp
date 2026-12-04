// Independent fixed-order search using row-difference collision masks.
// Unlike cover_reflections_csp.cpp this has no four-set constraints or domains.
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int q; vector<vector<int>> f;
vector<vector<uint32_t>> seen;
vector<pair<int,int>> remaining;
struct Change{int i,j;uint32_t old;}; vector<Change> trail;
uint64_t nodes=0,attempts=0,nodeLimit;
double timeLimit; Clock::time_point started; bool stopped=false;
string stopReason;
int mod(int x){x%=q;return x<0?x+q:x;}
double elapsed(){return chrono::duration<double>(Clock::now()-started).count();}
bool addDifference(int i,int j,int column){
  if(i>j)swap(i,j);
  uint32_t bit=1u<<mod(f[i][column]-f[j][column]);
  if(seen[i][j]&bit)return false;
  trail.push_back({i,j,seen[i][j]});seen[i][j]|=bit;return true;
}
bool put(int i,int j,int value){
  f[i][j]=f[j][i]=value;
  for(int k=0;k<q;++k)if(k!=i&&k!=j){
    if(f[k][j]>=0 && !addDifference(i,k,j))return false;
    if(f[k][i]>=0 && !addDifference(j,k,i))return false;
  }
  return true;
}
void rollback(size_t n){while(trail.size()>n){auto c=trail.back();trail.pop_back();seen[c.i][c.j]=c.old;}}
bool search(size_t at){
  ++nodes;
  if(nodes>=nodeLimit){stopped=true;stopReason="NODE_LIMIT";return false;}
  if((nodes&1023u)==0 && elapsed()>=timeLimit){stopped=true;stopReason="TIME_LIMIT";return false;}
  if(at==remaining.size())return true;
  auto [i,j]=remaining[at];
  for(int value=0;value<q;++value){
    ++attempts;size_t checkpoint=trail.size();
    if(put(i,j,value) && search(at+1))return true;
    rollback(checkpoint);f[i][j]=f[j][i]=-1;
    if(stopped)return false;
  }
  return false;
}
int main(int argc,char**argv){
  if(argc!=4)return 2;
  q=stoi(argv[1]);timeLimit=stod(argv[2]);nodeLimit=stoull(argv[3]);
  if(q<3||q>30)return 2;
  for(int i=2;i<q;++i)for(int j=i+1;j<q;++j)remaining.emplace_back(i,j);
  started=Clock::now();bool found=false;int patterns=0;
  for(int m1=1;m1<q&&!found&&!stopped;++m1)for(int m2=m1+1;m2<q&&!found&&!stopped;++m2){
    ++patterns;f.assign(q,vector<int>(q,-1));seen.assign(q,vector<uint32_t>(q));trail.clear();
    bool okay=true;
    for(int j=1;j<q;++j)if(!put(0,j,0)){okay=false;break;}
    int j=2;for(int x=0;x<q&&okay;++x)if(x!=m1&&x!=m2)if(!put(1,j++,x))okay=false;
    if(okay)found=search(0);
    if(elapsed()>=timeLimit&&!found){stopped=true;stopReason="TIME_LIMIT";}
  }
  cout<<"{\"q\":"<<q<<",\"found\":"<<(found?"true":"false")
      <<",\"exhaustive\":"<<(!found&&!stopped?"true":"false")
      <<",\"status\":\""<<(found?"WITNESS":stopped?stopReason:"EXHAUSTED")
      <<"\",\"nodes\":"<<nodes<<",\"value_attempts\":"<<attempts
      <<",\"row_patterns\":"<<patterns<<",\"total_row_patterns\":"<<(q-1)*(q-2)/2
      <<",\"seconds\":"<<elapsed();
  if(found){cout<<",\"matrix\":[";for(int i=0;i<q;++i){if(i)cout<<',';cout<<'[';
    for(int j=0;j<q;++j){if(j)cout<<',';if(i==j)cout<<"null";else cout<<f[i][j];}cout<<']';}cout<<']';}
  cout<<"}\n";
}
