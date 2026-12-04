#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Bits = vector<uint64_t>;
struct Key {
  Bits bits; int order;
  bool operator==(const Key& o) const { return order==o.order && bits==o.bits; }
};
struct KeyHash {
  size_t operator()(const Key& k) const {
    uint64_t x=k.order;
    for(uint64_t v:k.bits) { x^=v+0x9e3779b97f4a7c15ULL+(x<<6)+(x>>2); }
    return x;
  }
};
struct Entry { Key key; int parent, digit, depth; bool active=true; };
static const array<string,4> img={"12","23","14","32"};
static const vector<string> pairlist={"12","14","21","22","23","31","32","41","42"};
using Sig=array<int,17>;
void setbit(Bits& b,int a) { b[a/64]|=1ULL<<(a%64); }
int bit(int d,int i) { return (d>>i)&1; }
bool intersects(const Bits& x,const Bits& y) {
  for(size_t j=0;j<x.size();++j) if(x[j]&y[j])return true;
  return false;
}

int main(int argc,char**argv) {
  if(argc<6) {cerr<<"Usage: program arity maxstates c0 c1 [c2] modulus\n";return 2;}
  int ar=stoi(argv[1]), cap=stoi(argv[2]);
  if((ar!=2&&ar!=3)||argc!=5+ar)return 2;
  vector<int> cs(ar);
  for(int i=0;i<ar;++i)cs[i]=stoi(argv[3+i]);
  const int mod=stoi(argv[3+ar]);
  // An explicit extra input argument is the maximum number of digit columns; zero means unlimited.
  const int depthcap=stoi(argv[4+ar]);
  const int base=1<<ar, alph=2*base;
  int pn=1;for(int i=0;i<ar;++i)pn*=9;
  const int dead=4*pn, count=dead+1;
  array<array<int,3>,9> pd;
  for(int i=0;i<9;++i) {
    string doublepair=img[pairlist[i][0]-'1']+img[pairlist[i][1]-'1'];
    for(int j=0;j<3;++j) {
      string s=doublepair.substr(j,2);
      auto it=find(pairlist.begin(),pairlist.end(),s);
      if(it==pairlist.end())throw logic_error("pair not closed");
      pd[i][j]=int(it-pairlist.begin());
    }
  }
  vector<array<int,16>> trans(count);
  vector<int> cls(count);
  for(int i=0;i<count;++i) {
    if(i==dead) { trans[i].fill(dead);cls[i]=0;continue; }
    int cursor=i/4, diff=i%4-2;
    array<int,3> pp{};
    int sum=0;
    for(int j=0;j<ar;++j) { pp[j]=cursor%9; cursor/=9; sum+=cs[j]*(pairlist[pp[j]][0]-'0'); }
    cls[i]=(diff<=0 && (mod ? sum%mod!=0 : sum!=0));
    for(int d=0;d<alph;++d) {
      int ibit=bit(d,ar), dd=clamp(2*diff+bit(d,0)+ibit-bit(d,ar-1),-2,1);
      if(dd==1) {trans[i][d]=dead;continue;}
      int nxt=0;
      for(int j=ar;j-- >0;)nxt=9*nxt+pd[pp[j]][bit(d,j)+ibit];
      trans[i][d]=4*nxt+dd+2;
    }
  }
  // Moore refinement of the simultaneous-digit DFA, with its acceptance predicate fixed.
  int groups=2;
  while(true) {
    map<Sig,int> classify;
    vector<int> upd(count);
    for(int j=0;j<count;++j) {
      Sig s{};s[0]=cls[j];for(int d=0;d<alph;++d)s[d+1]=cls[trans[j][d]];
      auto [it,added]=classify.emplace(s,int(classify.size()));
      upd[j]=it->second;
    }
    cls.swap(upd);
    if(int(classify.size())==groups)break;
    groups=int(classify.size());
  }
  vector<array<int,16>> tr(groups);
  Bits accept((groups+63)/64,0);
  for(int j=0;j<count;++j) {
    for(int d=0;d<alph;++d)tr[cls[j]][d]=cls[trans[j][d]];
    if(j!=dead && j%4<=2) {
      int v=j/4,sum=0;
      for(int k=0;k<ar;++k) {sum+=cs[k]*(pairlist[v%9][0]-'0'); v/=9;}
      if(mod?sum%mod!=0:sum!=0)setbit(accept,cls[j]);
    }
  }
  auto t0=chrono::steady_clock::now();
  cout<<"{\"arity\":"<<ar<<",\"coefficient\":[";for(int i=0;i<ar;++i){if(i)cout<<",";cout<<cs[i];}
  cout<<"],\"modulus\":"<<mod<<",\"dfa_states\":"<<groups<<",\"cap\":"<<cap;
  vector<Entry> todo;
  unordered_map<Key,int,KeyHash> seen;
  Key root{Bits(accept.size(),0),0};
  setbit(root.bits,cls[2]); // (12,...,12) and difference 0 at zero-length prefix.
  todo.push_back({root,-1,-1,0});seen[root]=0;
  vector<vector<int>> minimal(1<<(ar-1)); minimal[0].push_back(0);
  auto incl=[](const Bits& a,const Bits& b) {
    for(size_t i=0;i<a.size();++i)if(a[i]&~b[i])return false;
    return true;
  };
  uint64_t subsumed=0,removed=0;
  int complete_order=(1<<(ar-1))-1,hit=-1,maxdepth=0;bool capped=false,depthcapped=false;
  for(size_t j=0;j<todo.size();++j) {
    if(!todo[j].active)continue;
    Key old=todo[j].key;int depth=todo[j].depth;
    maxdepth=max(maxdepth,depth);
    if(old.order==complete_order && !intersects(old.bits,accept)) {hit=int(j);break;}
    if(depthcap && depth>=depthcap) {depthcapped=true;continue;}
    for(int d=0;d<base;++d) {
      int order=old.order;bool legal=true;
      for(int z=0;z<ar-1;++z)if(!bit(order,z)){
        if(bit(d,z)>bit(d,z+1)){legal=false;break;}
        if(bit(d,z)<bit(d,z+1))order|=1<<z;
      }
      if(!legal)continue;
      Key next{Bits(accept.size(),0),order};
      for(size_t chunk=0;chunk<old.bits.size();++chunk) {
        uint64_t v=old.bits[chunk];
        while(v) {
          int q=64*int(chunk)+__builtin_ctzll(v);v&=v-1;
          setbit(next.bits,tr[q][d]);setbit(next.bits,tr[q][d+base]);
        }
      }
      // A dead state never witnesses failure, and its descendants are all dead.
      next.bits[cls[dead]/64]&=~(1ULL<<(cls[dead]%64));
      if(seen.find(next)!=seen.end())continue;
      auto& mins=minimal[order];
      bool dominated=false;
      for(int ix:mins)if(incl(todo[ix].key.bits,next.bits)){dominated=true;break;}
      if(dominated){++subsumed;continue;}
      if(int(seen.size())>=cap){capped=true;break;}
      mins.erase(remove_if(mins.begin(),mins.end(),[&](int ix){
        if(!incl(next.bits,todo[ix].key.bits))return false;
        todo[ix].active=false;++removed;return true;
      }),mins.end());
      int pos=int(todo.size());seen[next]=pos;
      todo.push_back({move(next),int(j),d,depth+1});
      mins.push_back(pos);
    }
    if(capped)break;
  }
  cout<<",\"reachable_seen\":"<<seen.size()<<",\"supersets_skipped\":"<<subsumed<<",\"dominated_states_removed\":"<<removed<<",\"max_depth_processed\":"<<maxdepth
      <<",\"capped\":"<<(capped?"true":"false")<<",\"depth_capped\":"<<(depthcapped?"true":"false")
      <<",\"witness\":";
  if(hit>=0){
    vector<int> path;for(int p=hit;todo[p].parent>=0;p=todo[p].parent)path.push_back(todo[p].digit);
    reverse(path.begin(),path.end());
    cout<<"[";for(int z=0;z<ar;++z){if(z)cout<<",";cout<<'"';for(int d:path)cout<<bit(d,z);cout<<'"';}cout<<"]";
  } else cout<<"null";
  cout<<",\"seconds\":"<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"}\n";

  if(const char* name=std::getenv("HANKEL_CLOSURE_PATH")) {
    if(hit>=0||capped||depthcapped)throw logic_error("incomplete automaton closure");
    ofstream cert(name);
    if(!cert)throw runtime_error("cannot write closure certificate");
    cert<<"{\"digit_order\":\"MSB\",\"pairs\":[";
    for(int k=0;k<9;++k) {if(k)cert<<",";cert<<'"'<<pairlist[k]<<'"';}
    cert<<"],\"groups\":[";
    for(int k=0;k<count;++k){if(k)cert<<",";cert<<cls[k];}
    cert<<"],\"basis\":[";
    for(int o=0;o<=complete_order;++o){
      if(o)cert<<",";
      cert<<"[";
      for(size_t l=0;l<minimal[o].size();++l){
        if(l)cert<<",";
        cert<<"[";bool first=true;
        const Bits& bits=todo[minimal[o][l]].key.bits;
        for(int k=0;k<groups;++k)if((bits[k/64]>>(k%64))&1){
          if(!first)cert<<",";
          first=false;cert<<k;
        }
        cert<<"]";
      }
      cert<<"]";
    }
    cert<<"]}\n";
  }
}
