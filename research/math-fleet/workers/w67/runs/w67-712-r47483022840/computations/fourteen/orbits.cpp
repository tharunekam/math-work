// Enumerate extension links over labeled one-vertex deletions of a 221-edge candidate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int MAX=14;
int N,WANT;
uint16_t ALL;
using Adj = std::array<uint16_t,MAX>;
using Clauses = std::array<Adj,MAX>;
struct State { Adj yes{}, no{}; };
int lo[MAX]{};
Clauses triangles{};
uint64_t nodes{}, stop{}, leaves{};
bool interrupted{};
void emit(const Adj& a);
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
  if(interrupted) return;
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
  if(ai==-1) { emit(s.yes); return; }
  State child=s;
  set(child.yes,ai,aj); visit(child);
  set(s.no,ai,aj); visit(s);
}

#include <string>
#include <sstream>
#include <unordered_map>
#include <fstream>
using H = Clauses;
void insert(H &a,int x,int y,int z) {
  a[x][y]|=1u<<z;a[y][x]|=1u<<z;a[x][z]|=1u<<y;
  a[z][x]|=1u<<y;a[y][z]|=1u<<x;a[z][y]|=1u<<x;
}
std::vector<std::string> sig(const H &h,int n) {
  std::array<int,MAX> d{}; for(int i=0;i<n;i++)for(int j=0;j<n;j++) d[i]+=pop(h[i][j]); 
  std::vector<std::string> S(n);
  for(int i=0;i<n;i++) {
    std::vector<std::pair<int,int>> f;for(int j=0;j<n;j++)if(i!=j)f.emplace_back(d[j]/2,pop(h[i][j]));
    std::sort(f.begin(),f.end()); S[i].push_back(char(d[i]/2)); 
    for(auto [v,p]:f) { S[i].push_back(char(v));S[i].push_back(char(p));}
  }
  return S;
}
std::string fingerprint(const std::vector<std::string>&s) { auto k=s;std::sort(k.begin(),k.end());std::string r;for(auto&v:k)r+=v;return r; }
bool iso(const H &a,const H &b,const std::vector<std::string> &sa,const std::vector<std::string> &sb,int n) {
 std::array<int,MAX> order{},used{},p{},nmatch{};
 for(int i=0;i<n;i++){order[i]=i;nmatch[i]=std::count(sa.begin(),sa.end(),sa[i]);}
 std::stable_sort(order.begin(),order.begin()+n,[&](int x,int y){return nmatch[x]<nmatch[y];});
 auto rec=[&](auto &&self,int k)->bool {
  if(k==n)return true;
  int x=order[k];
  for(int y=0;y<n;y++)if(!used[y]&&sa[x]==sb[y]){
   bool ok=true;
   for(int j=0;j<k&&ok;j++){int z=order[j],q=p[z];if(pop(a[x][z])!=pop(b[y][q])){ok=false;break;}
     for(int l=0;l<j;l++){int u=order[l];if(((a[x][z]>>u)&1)!=((b[y][q]>>p[u])&1)) {ok=false;break;}}
   }
   if(ok){used[y]=1;p[x]=y;if(self(self,k+1))return true;used[y]=0;}
  }
  return false;
 };
 return rec(rec,0);
}
struct Rep {H h;std::vector<std::string> s;};
std::unordered_map<std::string,std::vector<Rep>> reps;
int uniqueCount=0;uint64_t count=0;
void emit(const Adj &a) {
  H h=triangles;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if((a[i]>>j)&1)insert(h,i,j,N);
  int total=0;
  for(int i=0;i<=N;i++)for(int j=i+1;j<=N;j++)for(int k=j+1;k<=N;k++)if((h[i][j]>>k)&1){
    ++total;
    unsigned fourth=(h[i][j]&h[i][k]&h[j][k])>> (k+1);
    if(fourth)throw std::logic_error("non-free extension");
  }
  if(total!=WANT+int(([] (const H& g,int n){int z=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)z+=pop(g[i][j]);return z/3;})(triangles,N)))throw std::logic_error("cardinality mismatch");
  for(int i=0;i<N;i++)if(pop(a[i])<lo[i])throw std::logic_error("minimum degree violation");
  auto s=sig(h,N+1);auto& bin=reps[fingerprint(s)];count++;
  for(auto& R:bin)if(iso(h,R.h,s,R.s,N+1)) return;
  bin.push_back({h,s});uniqueCount++;
}
std::string bits(const H& h,int n){
 std::string s;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)s+=((h[i][j]>>k)&1)?'1':'0';
 return s;
}
H fromBits(const std::string&s,int n){
 H h{};int at=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++)if(s.at(at)=='1')insert(h,i,j,k);
 return h;
}
int main(int argc,char**argv) {
 // Seed file: on each line, bits of all triples in standard increasing order.
 if(argc<6)return 2;
 N=std::stoi(argv[1]);int target=std::stoi(argv[2]);stop=std::stoull(argv[3]);
 if(N<4||N>13)return 3;
 ALL=(1u<<N)-1;
 std::ifstream inf(argv[4]);std::ofstream ouf(argv[5]);if(!inf||!ouf)return 4;
 uint64_t parents=0;
 for(std::string s; std::getline(inf,s);){
  if(s.empty()) continue;
  if(s.size()!=size_t(N*(N-1)*(N-2)/6)||s.find_first_not_of("01")!=std::string::npos)return 5;
  triangles=fromBits(s,N);int old=std::count(s.begin(),s.end(),'1');
  WANT=target-old;
  if(WANT<0 || int64_t(N+1)*old<int64_t(N-2)*target)continue;
  for(int i=0;i<N;i++){int twice=0;for(int j=0;j<N;j++)twice+=pop(triangles[i][j]);lo[i]=std::max(0,WANT-twice/2);}
  parents++; visit(State{});
  if(interrupted) break;
 }
 std::vector<std::string> rows;
 for(auto& [key,rs]:reps)for(auto&r:rs)rows.push_back(bits(r.h,N+1));
 std::sort(rows.begin(),rows.end());for(auto&r:rows)ouf<<r<<"\n";
 std::cerr<<"n "<<N+1<<" E "<<target<<" parents "<<parents<<" nodes "<<nodes<<" links "<<count<<" iso_classes "<<uniqueCount<<" "<<(interrupted?"INCOMPLETE":"COMPLETE")<<"\n";
 return interrupted?9:0;
}
