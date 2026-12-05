#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <limits>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <vector>

using Matrix = std::array<int, 4>;
using Counts = std::vector<long long>;

int residue(int a, int n) { return (a % n + n) % n; }
int index(Matrix x, int n) { return ((x[0]*n+x[1])*n+x[2])*n+x[3]; }

std::array<Matrix,4> right_moves(Matrix x, int n) {
  auto [a,b,c,d] = x;
  return {{{b,residue(-a,n),d,residue(-c,n)},
           {residue(-b,n),a,residue(-d,n),c},
           {a,(a+b)%n,c,(c+d)%n},
           {a,residue(b-a,n),c,residue(d-c,n)}}};
}

std::vector<int> distances(const std::vector<std::array<int,4>>& edges, int root, int sheets) {
  std::vector<int> dist(edges.size()*sheets,-1);
  std::queue<int> todo;
  dist[root*sheets] = 0;
  todo.push(root*sheets);
  while (!todo.empty()) {
    int u=todo.front(); todo.pop();
    for (int x: edges[u/sheets]) {
      int v=x*sheets + (sheets==2 ? 1-(u%2) : 0);
      if (dist[v] < 0) { dist[v]=dist[u]+1; todo.push(v); }
    }
  }
  assert(std::find(dist.begin(),dist.end(),-1)==dist.end());
  return dist;
}

void compare(int n) {
  std::vector<Matrix> mats;
  std::vector<int> ids(n*n*n*n,-1);
  for(int a=0;a<n;a++) for(int b=0;b<n;b++)
    for(int c=0;c<n;c++) for(int d=0;d<n;d++)
      if(residue(a*d-b*c,n)==1) {
        Matrix x{a,b,c,d};
        ids[index(x,n)]=static_cast<int>(mats.size());
        mats.push_back(x);
      }
  std::vector<std::array<int,4>> edges(mats.size());
  for(size_t i=0;i<mats.size();i++) {
    auto next=right_moves(mats[i],n);
    for(int k=0;k<4;k++) { edges[i][k]=ids[index(next[k],n)]; assert(edges[i][k]>=0); }
  }
  int root=ids[index({1,0,0,1},n)];
  auto d=distances(edges,root,1), e=distances(edges,root,2);
  int D=*std::max_element(e.begin(),e.end());
  Counts H(D+2),B(D+2),A(D+2),Q(D+2),T(D+2),F(D+2);
  std::map<int,int> gaps;
  long long cross=0,horiz=0,unit=0;
  int min_flat=D+1;
  std::vector<int> losses(d.size(),std::numeric_limits<int>::max());
  std::deque<int> flood;
  for(size_t u=0;u<d.size();u++) {
    int l=e[2*u],r=e[2*u+1],g=std::abs(l-r);
    assert(std::min(l,r)==d[u] && g%2==1);
    ++gaps[g]; ++H[d[u]]; ++B[l]; ++B[r];
    for(int q=d[u]+1;q<d[u]+g;q+=2) ++Q[q];
    if(g==1) ++unit;
    int v=edges[u][2];
    if(d[v]==d[u]+1) ++T[d[u]];
    if(d[v]==d[u]) ++F[d[u]];
    for(int p=0;p<2;p++) {
      int h=e[2*u+p],k=e[2*v+1-p];
      assert(std::abs(h-k)==1);
      if(k==h+1) ++A[h];
    }
    for(int v:edges[u]) {
      if(d[u]==d[v]) {++horiz; min_flat=std::min(min_flat,d[u]); assert(g==1);
        if(losses[u]!=0) {losses[u]=0; flood.push_back(u);}
      }
      if((e[2*u]<e[2*u+1])!=(e[2*v+1]<e[2*v])) ++cross;
    }
  }
  // The second physical calculation uses only the base distances and the horizontal endpoints.
  while(!flood.empty()) {
    int v=flood.front(); flood.pop_front();
    for(int w:edges[v]) if(d[w]!=d[v]) {
      int cost=d[w]<d[v] ? 1 : 0;
      if(losses[w]>losses[v]+cost) {
        losses[w]=losses[v]+cost;
        if(cost) flood.push_back(w); else flood.push_front(w);
      }
    }
  }
  for(size_t i=0;i<d.size();i++) assert(2*losses[i]+1==std::abs(e[2*i]-e[2*i+1]));
  assert(gaps.rbegin()->first == std::abs(e[2*root]-e[2*root+1]));
  assert(gaps.rbegin()->first == 2*min_flat+1);
  long long cum=0, imbal=0, sH=0, sA=0;
  for(int k=0;k<=D+1;k++) {
    assert(B[k]==A[k]+(k?A[k-1]:0));
    assert(H[k]==T[k]+(k?T[k-1]:0)+F[k]);
    cum+=H[k]-A[k]; assert(cum==Q[k]);
    imbal+=Q[k]; sH+=k*H[k]; sA+=k*A[k];
  }
  assert(sA-sH==imbal && cross==horiz);
  long long sumgap=0;
  for(auto [g,k]:gaps) sumgap+=k*((g-1)/2);
  assert(sumgap==imbal);
  int cycles=0;
  std::vector<bool> seen(d.size());
  for(size_t u=0;u<d.size();u++) if(!seen[u]) {
    int v=u,len=0,flats=0;
    do {seen[v]=true;int w=edges[v][2];flats+=d[v]==d[w];v=w;++len;} while(v!=static_cast<int>(u));
    assert(len==n && flats%2==1); ++cycles;
  }
  std::cout<<n<<','<<d.size()<<','<<D<<','<<gaps.rbegin()->first<<','<<unit<<','<<imbal
           <<','<<horiz/2<<','<<min_flat<<','<<std::accumulate(F.begin(),F.end(),0LL)
           <<','<<cycles<<'\n';
}

int main(int argc,char**argv) {
  int limit=argc>1?std::atoi(argv[1]):55;
  assert(limit<100 && limit>=3);
  std::cout<<"n,base_states,cover_diameter,max_parity_delay,delay_one_states,transport_half_steps,undirected_horizontal_edges,first_horizontal_height,directed_horizontal_T_edges,T_cycles\n";
  for(int n=3;n<=limit;n+=2) compare(n);
}
