// Independent replay using connected components of local graphs, then a separate
// graph of conditional identifications between different translated fragments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int V=2187;
static int16_t add_table[V][V],negative_point[V];
int add(int u,int v){return add_table[u][v];}
int diff(int u,int v){return add_table[u][negative_point[v]];}
void vectors(){
 for(int u=0;u<V;u++)for(int v=0;v<V;v++){
  int a=u,b=v,s=0;
  for(int p=1;p<V;p*=3){s+=p*((a%3+b%3)%3);a/=3;b/=3;}
  add_table[u][v]=s;
 }
 for(int i=0;i<V;i++)negative_point[i]=add(i,i);
}
vector<int> list(istream&in){int n;in>>n;vector<int> a(n);for(int&x:a)in>>x;return a;}
struct RootedLine {
 array<int,3> line;
 vector<vector<int>> components;
 array<int,V> class_id;
 struct Owner{int f,offset,first,cell;};
 vector<Owner> owners;
};
struct Fragment {vector<int> points,impossible;vector<pair<int,int>> copies;};
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage: audit-global-incidence physical-input expected-memberships\n";return 2;}
 vectors();ifstream in(argv[1]);int Fnum,Lnum,Dnum;in>>Fnum>>Lnum>>Dnum;
 if(Fnum!=3481||Lnum!=37||Dnum!=218)throw runtime_error("bad header");
 array<int,V>D;D.fill(-1);for(int i=0;i<Dnum;i++){int d,t;in>>d>>t;D[d]=t;}
 vector<RootedLine>L(Lnum);
 for(auto&l:L){for(int&x:l.line)in>>x;int k;in>>k;for(int i=0;i<V;i++)l.class_id[i]=i;
  for(int i=0;i<k;i++){auto gi=list(in);for(int x:gi)l.class_id[x]=gi.front();l.components.push_back(move(gi));}}
 vector<Fragment> fs(Fnum);
 for(int f=0;f<Fnum;f++){auto&F=fs[f];F.points=list(in);F.impossible=list(in);int k;in>>k;
  for(int i=0;i<k;i++){int a,o;in>>a>>o;auto&l=L[a];F.copies.push_back({a,o});
   int first=-1;for(int x:F.points){int q=diff(x,o);if(find(l.line.begin(),l.line.end(),q)==l.line.end()){first=q;break;}}
   if(first<0)throw runtime_error("missing fourth point");l.owners.push_back({f,o,first,l.class_id[first]});
  }}
 // Derive a dense integer for each local component by graph traversal. The second
 // graph never stores vertices for individual points already identified locally.
 vector<int> vertex(Fnum*V,-1),stack;int total=0;
 for(int f=0;f<Fnum;f++){
  const auto&F=fs[f];vector<vector<uint16_t>> edges(V);
  auto link=[&](int x,int y){edges[x].push_back(y);edges[y].push_back(x);};
  for(auto [a,o]:F.copies)for(const auto&C:L[a].components)
   for(size_t j=1;j<C.size();j++)link(add(C[j-1],o),add(C[j],o));
  for(int x:F.points)for(int y=0;y<V;y++){
   int t=D[diff(x,y)];if(t<0)continue;
   int z=diff(t,add(x,y));if(y<z)link(y,z);
  }
  int row=f*V;
  for(int x=0;x<V;x++)if(vertex[row+x]<0){
   int component=total++;vertex[row+x]=component;stack.assign(1,x);
   while(!stack.empty()){int a=stack.back();stack.pop_back();
    for(int b:edges[a])if(vertex[row+b]<0){vertex[row+b]=component;stack.push_back(b);}}
  }
 }
 vector<uint64_t> edges;
 auto connect=[&](int a,int b){a=vertex[a];b=vertex[b];if(a!=b){if(a>b)swap(a,b);edges.push_back((uint64_t(a)<<32)|uint32_t(b));}};
 for(const auto& l:L)for(size_t i=0;i<l.owners.size();i++){
  const auto A=l.owners[i];for(size_t j=i+1;j<l.owners.size();j++){
   const auto B=l.owners[j];int a=A.f*V,b=B.f*V;
   if(A.cell==B.cell){for(int p=0;p<V;p++)connect(a+add(p,A.offset),b+add(p,B.offset));}
   else connect(a+add(B.first,A.offset),b+add(A.first,B.offset));
  }
 }
 sort(edges.begin(),edges.end());edges.erase(unique(edges.begin(),edges.end()),edges.end());
 vector<int> offsets(total+1,0);
 for(uint64_t e:edges){++offsets[(e>>32)+1];++offsets[uint32_t(e)+1];}
 for(int i=0;i<total;i++)offsets[i+1]+=offsets[i];
 auto write=offsets;vector<int> neighbors(2*edges.size());
 for(uint64_t e:edges){int a=e>>32,b=uint32_t(e);neighbors[write[a]++]=b;neighbors[write[b]++]=a;}
 vector<int> comp(total,-1);int count=0;
 for(int i=0;i<total;i++)if(comp[i]<0){stack.assign(1,i);comp[i]=count;
  while(!stack.empty()){int a=stack.back();stack.pop_back();for(int j=offsets[a];j<offsets[a+1];j++){
   int b=neighbors[j];if(comp[b]<0){comp[b]=count;stack.push_back(b);}
  }}++count;}
 for(int&v:vertex)v=comp[v];
 vector<uint8_t> state(count,0);
 for(int f=0;f<Fnum;f++){
  for(int p:fs[f].points)state[vertex[f*V+p]]|=1;
  for(int p:fs[f].impossible)state[vertex[f*V+p]]|=2;
 }
 vector<int> loc(V);
 for(int f=0;f<Fnum;f++){
  copy(vertex.begin()+f*V,vertex.begin()+(f+1)*V,loc.begin());sort(loc.begin(),loc.end());
  int required=count_if(loc.begin(),loc.end(),[&](int v){return bool(state[v]&1);});
  if(required>27)throw runtime_error("overfull");
  for(int i=0;i<V;){int j=i+1;while(j<V&&loc[i]==loc[j])j++;if(!(state[loc[i]]&1)&&j-i+required>27)state[loc[i]]|=2;i=j;}
 }
 ifstream expected(argv[2],ios::binary);int excluded=0,required=0;
 for(int i=0;i<Fnum*V;i++){
  int v=state[vertex[i]],want=expected.get();if(v==3||v!=want)throw runtime_error("incidence mismatch "+to_string(i));
  required+=v==1;excluded+=v==2;
 }
 if(expected.get()!=EOF)throw runtime_error("trailing data");
 cout<<"Verified "<<vertex.size()<<" statuses via "<<total<<" local groups, "<<edges.size()<<" undirected links and "<<count<<" global groups. Required "<<required<<", excluded "<<excluded<<".\n";
}
