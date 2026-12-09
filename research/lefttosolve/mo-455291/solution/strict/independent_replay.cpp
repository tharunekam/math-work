// Independent exhaustive audit of the strict two-pocket certificate after translation
// to integer point lists. This code uses disjoint-set components, not the
// construction checker's complement-chamber criterion. It does not establish
// a Lean theorem; the separate formal development has that obligation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int W=41,H=12,N=W*H;
using Board=array<unsigned char,N>;
array<vector<int>,N> near;
struct DSU {
  array<int,N> p;
  DSU(){iota(p.begin(),p.end(),0);}
  int find(int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
  void unite(int a,int b){a=find(a);b=find(b);if(a!=b)p[a]=b;}
};
struct Result { bool legal=false,win=false; Board board{}; int captured=0; };
Result play(const Board& before,int who,int allowance,const vector<int>& move){
  Result r; r.board=before;
  if((int)move.size()>allowance)return r;
  for(int v:move){if(v<0||v>=N||r.board[v])return r;r.board[v]=who;}
  DSU d;
  for(int v=0;v<N;v++)if(r.board[v])
    for(int u:near[v])if(u<v&&r.board[u]==r.board[v])d.unite(u,v);
  array<bool,N> liberty{};
  for(int v=0;v<N;v++)if(r.board[v])
    for(int u:near[v])if(!r.board[u])liberty[d.find(v)]=true;
  int enemy=0;
  for(int v=0;v<N;v++)if(r.board[v]==3-who){
    enemy++;if(!liberty[d.find(v)]){r.board[v]=0;r.captured++;}
  }
  liberty.fill(false);
  for(int v=0;v<N;v++)if(r.board[v]==who)
    for(int u:near[v])if(!r.board[u])liberty[d.find(v)]=true;
  for(int v=0;v<N;v++)if(r.board[v]==who&&!liberty[d.find(v)])return r;
  r.legal=true;r.win=enemy>0&&r.captured==enemy;return r;
}
array<uint64_t,6> histogram(const Board& b,int who,int q){
  assert(q==5);vector<int> free,chosen;for(int v=0;v<N;v++)if(!b[v])free.push_back(v);
  array<uint64_t,6> hist{};uint64_t checked=0;
  auto enumerate=[&](auto&& self,int index,int remaining)->void {
    if(!remaining){auto r=play(b,who,q,chosen);checked++;if(r.legal)hist[chosen.size()]++;return;}
    for(int i=index;i+remaining<=(int)free.size();i++){
      chosen.push_back(free[i]);self(self,i+1,remaining-1);chosen.pop_back();
    }
  };
  for(int k=0;k<=q;k++)enumerate(enumerate,0,k);
  cout<<"maximality alternatives "<<checked<<" free "<<free.size()<<" legal counts";
  for(auto n:hist)cout<<' '<<n;cout<<'\n';
  assert(checked==443704);
  assert((hist==array<uint64_t,6>{1,2,1,0,0,0}));return hist;
}
int essential_self_blocks(const Board& before,int who,int q,const vector<int>& move,int captures){
  Board b=before;for(int v:move)b[v]=who;
  DSU d;for(int v=0;v<N;v++)if(b[v]==who)
    for(int u:near[v])if(u<v&&b[u]==who)d.unite(u,v);
  array<bool,N> lib{};
  for(int v=0;v<N;v++)if(b[v]==who)
    for(int u:near[v])if(!b[u])lib[d.find(v)]=true;
  int checked=0;
  for(int omit:move)if(!lib[d.find(omit)]){
    vector<int> less;for(int v:move)if(v!=omit)less.push_back(v);
    auto alternative=play(before,who,q,less);
    assert(alternative.captured<captures);checked++;
  }
  return checked;
}
int main(){
  for(int v=0;v<N;v++){int x=v%W,y=v/W;
    if(x)near[v].push_back(v-1);if(x+1<W)near[v].push_back(v+1);
    if(y)near[v].push_back(v-W);if(y+1<H)near[v].push_back(v+W);
  }
  int count,prefix;cin>>count>>prefix;assert(count==464&&prefix==458);
  Board b{},repeat{};int who=1,q=1,repeatWho=0,repeatQ=0;
  for(int t=0;t<count;t++){
    int k,expectedCapture;cin>>k>>expectedCapture;vector<int> m(k);for(int& v:m)cin>>v;
    assert(cin.good());auto r=play(b,who,q,m);assert(r.legal&&!r.win);
    assert(r.captured==expectedCapture);
    int essential=essential_self_blocks(b,who,q,m,r.captured);
    if(k<q){auto hist=histogram(b,who,q);for(int j=k+1;j<=q;j++)assert(hist[j]==0);}
    if(t<456)assert(k==1&&q==1&&r.captured==0);
    if(t>=prefix){assert(r.captured>0);cout<<"cycle turn "<<t-prefix+1<<" player "<<who<<" allowance "<<q<<" placed "<<k<<" captured "<<r.captured<<" essential self-blocking placements "<<essential<<'\n';}
    b=r.board;who=3-who;q=r.captured+1;
    if(t+1==prefix){repeat=b;repeatWho=who;repeatQ=q;}
  }
  assert(b==repeat&&who==repeatWho&&q==repeatQ);
  cout<<"PASS every temporarily self-blocking placement is individually capture-essential; 458 legal nonterminal prefix turns; 6 legal nonterminal capturing cycle turns; board, player, allowance repeat\n";
}
