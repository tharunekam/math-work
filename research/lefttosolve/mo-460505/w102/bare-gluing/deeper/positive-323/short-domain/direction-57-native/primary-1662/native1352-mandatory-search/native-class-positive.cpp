// Saturate physically known positive memberships under signed joins and archived class equalities.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481,Q=N*F;
struct Step {int x,y,z,destination;};
struct Failure {bool exterior=false; vector<int> points;};
using Table = array<pair<int,int>,13>;
template<class T> vector<T> read_exact(const string& name,size_t n) {
  ifstream in(name,ios::binary); vector<T> b(n);in.read(reinterpret_cast<char*>(b.data()),n*sizeof(T));
  if(!in||in.peek()!=EOF)throw runtime_error("input size: "+name);return b;
}
int add3(int a,int b){
  int s=0,m=1;while(a||b){s+=m*((a%3+b%3)%3);a/=3;b/=3;m*=3;}return s;
}
struct Ground {
  vector<int> ring;
  vector<uint8_t> flags;
  vector<int16_t> add;
  array<int,N> opp,base;
  vector<vector<int>> positives;
  map<pair<int,int>,Table> bank;
  Ground(const string& dir):ring(Q),flags(read_exact<uint8_t>(dir+"/physical.u8",Q)),add(N*N),positives(F){
    auto label=read_exact<int>(dir+"/classes.u32",Q);
    for(int i=0;i<Q;i++)ring[i]=i;
    for(int i=0;i<Q;i++)if(label[i]!=i){if(label[i]<0||label[i]>=i||label[label[i]]!=label[i])throw runtime_error("class roots");swap(ring[i],ring[label[i]]);}
    for(int f=0;f<F;f++)for(int x=0;x<N;x++)if(flags[f*N+x]==1)positives[f].push_back(x);
    for(int x=0;x<N;x++){opp[x]=add3(x,x);for(int y=0;y<N;y++)add[x*N+y]=add3(x,y);}
    base.fill(-1);int d,t;ifstream in(dir+"/bare.txt");
    while(in>>d>>t)base[d]=base[opp[d]]=t;
    if(count_if(base.begin(),base.end(),[](int x){return x>=0;})!=218)throw runtime_error("original signed axes");
    ifstream rows(dir+"/rows.bin",ios::binary);unsigned char rec[55];
    auto u16=[&](int k){return rec[k]+256*rec[k+1];};
    while(rows.read(reinterpret_cast<char*>(rec),55)){Table tab;for(int i=0;i<13;i++)tab[i]={u16(3+4*i),u16(5+4*i)};bank[{int(rec[0]),u16(1)}]=tab;}
    if(bank.size()!=59984)throw runtime_error("bank size");
  }
  int plus(int x,int y)const{return add[x*N+y];}
};
struct Instance {
  const Ground& g; array<int,N> signed_sum;
  vector<vector<int>> p;
  vector<int> queue;
  unordered_map<int,Step> derivation;
  Failure terminal;
  int joins=0;
  Instance(const Ground& geom, const vector<pair<int,int>>& choices):g(geom),signed_sum(g.base),p(g.positives){
    for(auto k:choices)for(auto [d,t]:g.bank.at(k)){
      if(signed_sum[d]>=0&&signed_sum[d]!=t)throw runtime_error("unexpected signed inconsistency");
      signed_sum[d]=signed_sum[g.opp[d]]=t;
    }
    for(int f=0;f<F;f++)for(int x:p[f])queue.push_back(f*N+x);
  }
  bool known(int i)const{return g.flags[i]==1||derivation.count(i);}
  bool add_positive(int x,int y,int z){
    if(known(z))return true;
    int i=z;do{
      if(!known(i)){
        derivation.emplace(i,Step{x,y,z,i});
        if(g.flags[i]==2){terminal={true,{i}};return false;}
        const int f=i/N;p[f].push_back(i%N);queue.push_back(i);
        if(p[f].size()==28){for(int a:p[f])terminal.points.push_back(a+f*N);return false;}
      }
      i=g.ring[i];
    }while(i!=z);
    return true;
  }
  bool close(){
    for(size_t k=0;k<queue.size();k++){
      const int ix=queue[k],f=ix/N,x=ix%N;
      for(size_t j=0;j<p[f].size();j++){
        const int y=p[f][j];if(x==y)continue;
        const int diff=g.plus(x,g.opp[y]),sum=signed_sum[diff];if(sum<0)continue;
        const int z=g.plus(sum,g.opp[g.plus(x,y)])+f*N;
        if(known(z))continue;
        joins++;if(!add_positive(ix,y+f*N,z))return false;
      }
    }
    return true;
  }
  void emit_trace(int i,unordered_map<int,bool>& seen,vector<Step>& steps)const{
    if(g.flags[i]==1||seen[i])return;
    auto h=derivation.find(i);if(h==derivation.end())throw runtime_error("missing derivation");
    seen[i]=true;emit_trace(h->second.x,seen,steps);emit_trace(h->second.y,seen,steps);steps.push_back(h->second);
  }
  void output(int mark,int id,bool viable)const{
    cout<<"{\"mark\":"<<mark<<",\"id\":"<<id;
    if(viable){cout<<",\"status\":\"saturated\",\"additional_positive\":"<<derivation.size()<<",\"joins\":"<<joins<<"}\n";return;}
    vector<Step> steps;unordered_map<int,bool> seen;
    for(int i:terminal.points)emit_trace(i,seen,steps);
    cout<<",\"terminal\":\""<<(terminal.exterior?"exterior":"capacity")<<"\",\"physical_ids\":[";
    for(size_t k=0;k<terminal.points.size();k++){if(k)cout<<',';cout<<terminal.points[k];}
    cout<<"],\"steps\":[";
    for(size_t j=0;j<steps.size();j++){if(j)cout<<',';auto a=steps[j];cout<<'['<<a.x<<','<<a.y<<','<<a.z<<','<<a.destination<<']';}
    cout<<"]}\n";
  }
};
int main(int argc,char**argv){
  if(argc!=3){cerr<<"usage: native-class-positive DATA INPUT_ROWS_TSV\n";return 2;}
  Ground ground(argv[1]);ifstream requests(argv[2]);int mark,id;
  while(requests>>mark>>id){
    Instance instance(ground,{{7,1352},{mark,id}});
    bool viable=instance.close();instance.output(mark,id,viable);cout.flush();
  }
}
