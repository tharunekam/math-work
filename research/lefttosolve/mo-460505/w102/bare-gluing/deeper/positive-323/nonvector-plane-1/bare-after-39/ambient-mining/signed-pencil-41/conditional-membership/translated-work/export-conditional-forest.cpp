// Scan conditional memberships in translated ternary planes. All discovery records
// are replayed on the physical points by a separate implementation before use.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
using Row=vector<int>;
using Edge=array<int,6>;
static int low[81][81], negv[N];
int plus3(int a,int b){return low[a%81][b%81]+81*low[a/81][b/81];}
int sub3(int a,int b){return plus3(a,negv[b]);}
int rep(int a){return min(a,negv[a]);}
int axis(int a,int b){return rep(sub3(a,b));}
template<class T>vector<T> readbin(const string&file,size_t count){
 vector<T> a(count);ifstream f(file,ios::binary);
 if(!f.read((char*)a.data(),count*sizeof(T))||f.peek()!=EOF)throw runtime_error("incorrect "+file);
 return a;
}
template<class T>void arrayout(ostream&out,const T&x){out<<'[';bool first=true;for(auto a:x){if(!first)out<<',';out<<a;first=false;}out<<']';}
struct Input{
 vector<uint32_t> ids;vector<uint8_t> flags,base,mask;vector<int> positives,roots;
 vector<Row> initial;
 array<int,N> original;
 Input():ids(readbin<uint32_t>("export.groups",F*N)),flags(readbin<uint8_t>("physical-6118.bin",F*N)),base(F*N),mask(readbin<uint8_t>("forbidden.raw",597872)),initial(F){
  original.fill(-1);ifstream in("native-initial.txt");int d,t;
  while(in>>d>>t){original[d]=t;roots.push_back(d);}if(roots.size()!=109)throw runtime_error("original signs");
  for(int c=0;c<F*N;++c){base[ids[c]]|=flags[c];if(flags[c]==1){positives.push_back(c);initial[c/N].push_back(c%N);}}
 }
};
struct Search{
 const Input&I; int t; vector<int> ds;array<int,N> signs;
 unordered_map<int,int> parent,rank;unordered_map<int,int> state;
 vector<Edge> edges;vector<int> forced;vector<Row> rows, fresh;
 Search(const Input&i,int q):I(i),t(q),signs(i.original),rows(i.initial),fresh(F){
  set<int> arms={41,rep(plus3(41,q)),rep(sub3(41,q))};
  for(int a:arms){if(signs[a]>=0&&signs[a]!=q)throw runtime_error("signed conflict"); signs[a]=q;ds.push_back(a);}
 }
 int root(int k){auto it=parent.find(k);if(it==parent.end())return k;int r=k;while(parent.find(r)!=parent.end())r=parent.at(r);while(k!=r){int z=parent.at(k);parent[k]=r;k=z;}return r;}
 int val(int k){k=root(k);auto it=state.find(k);return it==state.end()?I.base[k]:it->second;}
 int status(int f,int x){return val(I.ids[f*N+x]);}
 void lines(int cell,const vector<int>&dirs){
  int f=cell/N,x=cell%N;
  for(int e:dirs){int s=signs[e];for(int zdir:{e,negv[e]}){
   int y=plus3(x,zdir),z=sub3(s,plus3(x,y));if(y>=z)continue;
   int k=root(I.ids[f*N+y]),l=root(I.ids[f*N+z]);if(k==l)continue;
   int v=val(k)|val(l);if(v==3)throw runtime_error("previous conditional contradiction");
   edges.push_back({f,x,y,z,e,s});if(rank[k]<rank[l])swap(k,l);if(rank[k]==rank[l])++rank[k];
   parent[l]=k;state[k]=v;
  }}
 }
 void propagate(){
  for(int c:I.positives)lines(c,ds);
  unordered_set<int> visited;
  while(true){
   unordered_set<int> newly;
   for(auto&it:rank){int k=it.first;if(!I.base[k]&&!visited.count(k)&&val(k)==1)newly.insert(k);}
   if(newly.empty())break;
   vector<int> wave;
   for(int c=0;c<F*N;++c)if(newly.count(I.ids[c])){int f=c/N,x=c%N;rows[f].push_back(x);fresh[f].push_back(x);wave.push_back(c);}
   visited.insert(newly.begin(),newly.end());forced.insert(forced.end(),wave.begin(),wave.end());
   for(int c:wave){lines(c,ds);lines(c,I.roots);}
  }
  for(auto&row:rows)sort(row.begin(),row.end());
 }
 void export_forest(){
  ofstream forest("trace-"+to_string(t)+".bin",ios::binary),points("points-"+to_string(t)+".bin",ios::binary);
  for(const auto&e:edges){array<uint16_t,6> packed;copy(e.begin(),e.end(),packed.begin());forest.write((const char*)packed.data(),sizeof(packed));}
  for(int x:forced){uint32_t c=x;points.write((const char*)&c,sizeof(c));}
  if(!forest||!points)throw runtime_error("conditional output");
 }
};
int main(int argc,char**argv){
 for(int a=0;a<81;++a)for(int b=0;b<81;++b){int v=0;for(int p=1;p<81;p*=3)v+=((a/p+b/p)%3)*p;low[a][b]=v;}
 for(int i=0;i<N;++i)negv[i]=plus3(i,i);
 Input input;
 for(int i=1;i<argc;++i){Search scan(input,stoi(argv[i]));scan.propagate();scan.export_forest();cout<<scan.t<<" conditional points "<<scan.forced.size()<<" line equalities "<<scan.edges.size()<<endl;}
}
