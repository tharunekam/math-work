// Equality and capacity constraints for memberships in translated, prescribed Steiner planes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187;
static int16_t plus3[N][N],neg3[N];
int plus_point(int a,int b){return plus3[a][b];}
int subtract_point(int a,int b){return plus3[a][neg3[b]];}
void arithmetic(){
 for(int a=0;a<N;++a)for(int b=0;b<N;++b){int s=0;for(int k=1;k<N;k*=3)s+=k*((a/k+b/k)%3);plus3[a][b]=s;}
 for(int a=0;a<N;++a)neg3[a]=plus3[a][a];
}
struct UF{
 vector<int> parent; vector<uint8_t> rank;
 UF(int n):parent(n),rank(n,0){iota(parent.begin(),parent.end(),0);}
 int root(int x){while(x!=parent[x]){parent[x]=parent[parent[x]];x=parent[x];}return x;}
 bool unite(int x,int y){x=root(x);y=root(y);if(x==y)return false;if(rank[x]<rank[y])swap(x,y);parent[y]=x;if(rank[x]==rank[y])++rank[x];return true;}
};
struct Alignment{int pencil,origin,block_point;};
struct Fragment{vector<int> points,excluded;vector<Alignment> align;};
struct Pencil{array<int,3> line;vector<vector<int>> groups;array<int,N> representative;vector<array<int,3>> owners;};
vector<int> read_list(istream&in){int n;in>>n;vector<int> x(n);for(auto&v:x)in>>v;return x;}
int main(int argc,char**argv){
 if(argc!=3){cerr<<"Usage: global-incidence input.txt output-prefix\n";return 2;}
 arithmetic();ifstream in(argv[1]);int nf,nl,nd;in>>nf>>nl>>nd;if(nf!=3481||nl!=37||nd!=218)throw runtime_error("invalid input");
 vector<pair<int,int>> D;for(int i=0;i<nd;++i){int d,t;in>>d>>t;D.push_back({d,t});}
 vector<Pencil> pencils(nl);for(auto& p:pencils){for(auto&x:p.line)in>>x;int ng;in>>ng;iota(p.representative.begin(),p.representative.end(),0);
  for(int j=0;j<ng;++j){auto g=read_list(in);for(int x:g)p.representative[x]=g[0];p.groups.push_back(move(g));}}
 vector<Fragment> fs(nf);
 for(int f=0;f<nf;++f){auto&F=fs[f];F.points=read_list(in);F.excluded=read_list(in);int na;in>>na;for(int j=0;j<na;++j){Alignment a;in>>a.pencil>>a.origin>>a.block_point;F.align.push_back(a);
   auto&p=pencils[a.pencil];p.owners.push_back({f,a.origin,p.representative[a.block_point]});}}
 if(!in)throw runtime_error("truncated");
 UF uf(nf*N);long long same_line=0,own=0,nonlocal=0,knownpairs=0;
 for(int f=0;f<nf;++f){const auto&F=fs[f];int row=f*N;
  for(const auto&a:F.align){for(const auto&C:pencils[a.pencil].groups){int z=row+plus_point(C[0],a.origin);
    for(size_t i=1;i<C.size();++i)own+=uf.unite(z,row+plus_point(C[i],a.origin));}}
  // Q contains x. For each prescribed line through x, the two other points
  // have equivalent membership in Q. Choose actual known Steiner line triples.
  for(int x:F.points)for(auto[d,t]:D){
    int y=plus_point(x,d),z=subtract_point(t,plus_point(x,y));
    if(y<z)knownpairs+=uf.unite(row+y,row+z);
  }
 }
 cerr<<"within_fragment pencil "<<own<<" fixed-point line equivalences "<<knownpairs<<"\n";
 for(const auto&p:pencils)for(size_t i=0;i<p.owners.size();++i){auto [f,o,u]=p.owners[i];
  for(size_t j=0;j<i;++j){auto [g,v,w]=p.owners[j];
   if(u==w){
     // The two planes through the same line also contain the same off-line block.
     // Their incidence indicators agree after translation, for every ambient point.
     for(int q=0;q<N;++q)same_line+=uf.unite(f*N+plus_point(q,o),g*N+plus_point(q,v));
   }else{
     // Either off-line block meeting the other plane identifies the two planes.
     nonlocal+=uf.unite(f*N+plus_point(w,o),g*N+plus_point(u,v));
   }
  }
 }
 cerr<<"cross_fragment equality "<<same_line<<" symmetric incidence "<<nonlocal<<"\n";
 const int total=nf*N;vector<uint8_t> val(total,0); // 1 required, 2 excluded
 for(int f=0;f<nf;++f){for(auto x:fs[f].points)val[uf.root(f*N+x)]|=1;for(auto x:fs[f].excluded)val[uf.root(f*N+x)]|=2;}
 auto conflict=[&](){for(int v=0;v<total;++v)if(val[v]==3){cerr<<"CONTRADICTION variable class "<<v<<"\n";return v;}return -1;};
 int clash=conflict();
 vector<int> seen(total,-1);vector<int16_t> local_count(total,0);vector<int> observed;
 int prefix_n=0,positives=0;long long negatives=0,merges=0,capacity=0;
 if(clash<0){for(int f=0;f<nf;++f){
    int npos=0;observed.clear();
    for(int x=0;x<N;++x){int q=uf.root(f*N+x);if(seen[q]!=f){seen[q]=f;local_count[q]=0;observed.push_back(q);}++local_count[q];if(val[q]&1)++npos;}
    if(npos>27){cerr<<"CONTRADICTION overfull fragment "<<f<<" with "<<npos<<" required\n";clash=-2;break;}
    for(int q:observed)if(!(val[q]&1)&&local_count[q]>27-npos){if(!val[q])++capacity;val[q]|=2;}
    positives+=npos;merges+=npos-(int)fs[f].points.size();
 }}
 if(clash<0)clash=conflict();
 if(clash>=0){ofstream file(string(argv[2])+".conflict");file<<clash<<"\n";
     for(int f=0;f<nf;++f){for(int x:fs[f].points)if(uf.root(f*N+x)==clash)file<<"positive "<<f<<" "<<x<<"\n";for(int x:fs[f].excluded)if(uf.root(f*N+x)==clash)file<<"negative "<<f<<" "<<x<<"\n";}}
 if(clash!=-1)return 1;
 ofstream output(string(argv[2])+".bin",ios::binary);
 for(int f=0;f<nf;++f){int available=N;for(int x=0;x<N;++x){int q=uf.root(f*N+x);uint8_t s=val[q];output.put((char)s);if(s==2){++negatives;--available;}}if(available<27){cerr<<"CONTRADICTION too few available points in "<<f<<"\n";return 3;}}
 cerr<<"confirmed positives "<<positives<<" new "<<merges<<" negative cells "<<negatives<<" capacity classes "<<capacity<<"\n";
}
