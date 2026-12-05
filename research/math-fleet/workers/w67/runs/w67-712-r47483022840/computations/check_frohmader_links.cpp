// Enumerate extension links over labeled one-vertex deletions of a 221-edge candidate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int N = 13, WANT = 47;
constexpr uint16_t ALL = (1u << N)-1;
using Adj = std::array<uint16_t,N>;
using Clauses = std::array<Adj,N>;
struct State { Adj yes{}, no{}; };
int lo[N]{};
Clauses triangles{};
uint64_t nodes{}, stop{}, leaves{};
bool found{}, interrupted{};
int pop(unsigned x) { return std::popcount(x); }
void set(Adj &a,int i,int j) { a[i]|=1u<<j; a[j]|=1u<<i; }
bool propagate(State &s) {
  while(true) {
    bool change=false;
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if((s.yes[i]>>j)&1) {
      uint16_t other=triangles[i][j]&s.yes[i]&~s.no[j];
      if(other&s.yes[j]) return false;
      for(;other;other&=other-1) { set(s.no,j,std::countr_zero(other)); change=true; }
      other=triangles[i][j]&s.yes[j]&~s.no[i];
      if(other&s.yes[i]) return false;
      for(;other;other&=other-1) { set(s.no,i,std::countr_zero(other)); change=true; }
    }
    int nY=0,nP=0,totalLo=0;
    for(int i=0;i<N;i++) {
      if(s.yes[i]&s.no[i]) return false;
      int poss=N-1-pop(s.no[i]), use=pop(s.yes[i]);
      if(poss<lo[i]) return false;
      nP+=poss; nY+=use; totalLo+=std::max(lo[i],use);
    }
    if(totalLo>2*WANT || nY>2*WANT || nP<2*WANT) return false;
    for(int i=0;i<N;i++) {
      int used=pop(s.yes[i]), poss=N-1-pop(s.no[i]);
      // Every other vertex needs at least max(base deficit,currently selected edges).
      int cap=2*WANT-totalLo+std::max(used,lo[i]);
      uint16_t free=ALL & ~(s.yes[i]|s.no[i]|(1u<<i));
      if(!free) continue;
      if(used==cap || nY==2*WANT) {
        for(;free;free&=free-1) set(s.no,i,std::countr_zero(free));
        change=true;
      } else if(poss==lo[i] || nP==2*WANT) {
        for(;free;free&=free-1) set(s.yes,i,std::countr_zero(free));
        change=true;
      }
    }
    if(!change) return true;
  }
}
void visit(State s) {
  if(found||interrupted) return;
  if(++nodes>stop) { interrupted=true; return; }
  if(!propagate(s)) { ++leaves; return; }
  // Choose an undecided pair which rules out many other pairs if selected.
  int best=-1,ai=-1,aj=-1;
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) {
    if(((s.yes[i]|s.no[i])>>j)&1) continue;
    int tightA=lo[i]+pop(s.no[i]),tightB=lo[j]+pop(s.no[j]);
    int hit=pop(triangles[i][j]&s.yes[i]&~s.no[j])
           +pop(triangles[i][j]&s.yes[j]&~s.no[i]);
    int score=10*hit+tightA+tightB;
    if(score>best) { best=score;ai=i;aj=j; }
  }
  if(ai==-1) { found=true;return; }
  State child=s;
  set(child.yes,ai,aj); visit(child);
  set(s.no,ai,aj); visit(s);
}
int main(int argc,char **argv) {
  stop=argc>1?std::stoull(argv[1]):50000000ull;
  std::vector<std::array<int,3>> es;
  for(int a,b,c;std::cin>>a>>b>>c;) es.push_back({a,b,c});
  if(es.size()!=174) return 2;
  std::array<int,N> deg{};
  for(auto T:es) {
    auto [a,b,c]=T;
    if(a<0||a>=b||b>=c||c>=N || ((triangles[a][b]>>c)&1)) return 3;
    for (int z:T) deg[z]++;
    for(int x:T) for(int y:T) for(int z:T) if(x!=y&&x!=z&&y!=z) triangles[x][y]|=1u<<z;
  }
  for(int i=0;i<N;i++) lo[i]=47-deg[i];
  std::cout<<"old_degrees";for(int x:deg)std::cout<<" "<<x;std::cout<<"\n";
  visit(State{});
  std::cout<<"nodes "<<nodes<<" rejected "<<leaves<<" state "<<(found?"SAT":interrupted?"INCOMPLETE":"UNSAT")<<"\n";
}
