// Construct a neutral core. Unused labels with both high slots free can subsequently form digons.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using B=array<U,3>;
struct Row{B o{},i{};U lo=0,li=0;int f=0,r=0,type;};
struct State{B o{},i{};U lo=0,li=0;int f=0,r=0;array<int,47> rows{};int length=0,score=0;};
vector<Row> rows;vector<int> incoming[160],outgoing[160],primary;B initialO{},initialI{};mt19937 rng;long long evaluated=0;int best=-1;
void bit(B&b,int x){b[x/64]|=1ULL<<(x%64);}int pc(U x){return __builtin_popcountll(x);}
bool fits(const State&s,const Row&r){return !(s.lo&r.lo)&&!(s.li&r.li)&&!(s.o[0]&r.o[0])&&!(s.o[1]&r.o[1])&&!(s.o[2]&r.o[2])&&!(s.i[0]&r.i[0])&&!(s.i[1]&r.i[1])&&!(s.i[2]&r.i[2])&&s.f+r.f<=13&&s.r+r.r<=13;}
State add(const State&s,int j){State t=s;auto&r=rows[j];for(int k=0;k<3;k++){t.o[k]|=r.o[k];t.i[k]|=r.i[k];}t.lo|=r.lo;t.li|=r.li;t.f+=r.f;t.r+=r.r;t.rows[t.length++]=j;return t;}
struct Defects{B in{},out{},both{};int din=0,dout=0,common=0;};
Defects measure(const State&s){Defects d;for(int k=0;k<3;k++){U o=initialO[k]&~s.o[k],i=initialI[k]&~s.i[k];d.in[k]=i&~o;d.out[k]=o&~i;d.both[k]=o&i;d.din+=pc(d.in[k]);d.dout+=pc(d.out[k]);d.common+=pc(d.both[k]);}return d;}
U hash_state(const State&s){U h=1469598103934665603ULL;for(auto w:s.o){h^=w;h*=1099511628211ULL;}for(auto w:s.i){h^=w;h*=1099511628211ULL;}return ((h^s.lo)*1099511628211ULL)^s.li;}
void save(ofstream&log,const State&s,const Defects&d,int value){static unordered_set<U> saved;if(value<99||!saved.insert(hash_state(s)).second||saved.size()>350)return;best=max(best,value);log<<"{\"score_with_digons\":"<<value<<",\"uncovered_in_only\":"<<d.din<<",\"uncovered_out_only\":"<<d.dout<<",\"common_pool\":"<<d.common<<",\"q\":"<<s.f<<",\"evaluated\":"<<evaluated<<",\"rows\":[";for(int i=0;i<s.length;i++)log<<(i?",":"")<<s.rows[i];log<<"]}\n";log.flush();}
int main(int argc,char**argv){if(argc!=6)return 2;ifstream f(argv[1]);ofstream log(argv[2]);int secs=stoi(argv[3]),width=stoi(argv[4]);rng.seed(stoi(argv[5]));int n,v,nr;f>>n;while(n--){f>>v;bit(initialO,v);}f>>n;while(n--){f>>v;bit(initialI,v);}f>>nr;
 for(int j=0;j<nr;j++){int k,len;f>>k>>len;Row r;r.type=k;r.f=k==2||k==4;r.r=k==3||k==4;
  while(len--){int a,b;f>>a>>b;if(a>=0){bit(r.o,a);if(k!=1)outgoing[a].push_back(j);}else r.lo|=1ULL<<(-a);if(b>=0){bit(r.i,b);if(k!=1)incoming[b].push_back(j);}else r.li|=1ULL<<(-b);}if(k==1)primary.push_back(j);rows.push_back(r);}
 auto end=chrono::steady_clock::now()+chrono::seconds(secs);int restarts=0;
 while(chrono::steady_clock::now()<end){++restarts;vector<State> beam;for(int j:primary)beam.push_back(add(State{},j));
  for(int depth=0;depth<33&&!beam.empty();depth++){vector<State> next;unordered_set<U> unique;
   for(auto&s:beam){if(chrono::steady_clock::now()>=end)break;auto d=measure(s);if(s.f==s.r){save(log,s,d,100-d.din-(d.common%2));if(best==100){cout<<"complete\n";return 0;}}
    vector<pair<int,int>> ranked;auto collect=[&](B mask,bool in){for(int k=0;k<3;k++){U z=mask[k];while(z){int b=64*k+__builtin_ctzll(z);z&=z-1;auto&ls=in?incoming[b]:outgoing[b];int tag=in?b:160+b;long long available=0;for(int id:ls)available+=fits(s,rows[id]);ranked.emplace_back(available,tag);}}};
    if(d.din)collect(d.in,true);if(d.dout)collect(d.out,false);if(!d.din&&!d.dout)collect(d.both,true);
    if(ranked.empty())continue;sort(ranked.begin(),ranked.end());int take=min(4,(int)ranked.size());if(ranked.size()>4 && rng()%3==0)swap(ranked[3],ranked[3+rng()%(ranked.size()-3)]);
    for(int t=0;t<take;t++){int tag=ranked[t].second;auto&ls=tag<160?incoming[tag]:outgoing[tag-160];vector<pair<int,int>> rankedrows;
     for(int id:ls){auto&r=rows[id];if(!fits(s,r))continue;++evaluated;State a=add(s,id);auto x=measure(a);int imbalance=abs(a.f-a.r);int quality=(x.din+x.dout+imbalance)*100+rng()%220;rankedrows.emplace_back(quality,id);}
     int keep=min(28,(int)rankedrows.size());if(keep<rankedrows.size())nth_element(rankedrows.begin(),rankedrows.begin()+keep,rankedrows.end());for(int j=0;j<keep;j++){State a=add(s,rankedrows[j].second);a.score=rankedrows[j].first;if(unique.insert(hash_state(a)).second)next.push_back(a);}
    }
   }
   int nnext=min(width,(int)next.size());if(nnext<next.size()){nth_element(next.begin(),next.begin()+nnext,next.end(),[](auto&a,auto&b){return a.score<b.score;});next.resize(nnext);}beam.swap(next);
  }
 }
 cout<<"best="<<best<<" evaluated="<<evaluated<<" restarts="<<restarts<<'\n';
}
