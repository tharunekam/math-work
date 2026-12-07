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
 bool blocked(int d,int s)const{int bit=d*N+s;return I.mask[bit/8]&(1<<(bit%8));}
 ofstream events;
 int round_no=0,plane_links=0,derived_lines=0; bool fail=false;
 set<int> known_positive;
 vector<int> last_new;
 void begin_trace(){
  events.open("new-glue-"+to_string(t)+".txt");
  ifstream forest("trace-"+to_string(t)+".bin",ios::binary);
  array<uint16_t,6> e;
  while(forest.read((char*)e.data(),12)){
   int f=e[0],x=e[1],y=e[2],z=e[3];
   if(status(f,x)!=1)throw runtime_error("input positive anchor absent");
   if(!link(I.ids[f*N+y],I.ids[f*N+z]))throw runtime_error("input conflict");
  }
  if(forest.gcount()||!forest.eof())throw runtime_error("input forest size");
  ifstream points("points-"+to_string(t)+".bin",ios::binary);int c;
  while(points.read((char*)&c,4)){
   int f=c/N,x=c%N;
   if(status(f,x)!=1||I.flags[c])throw runtime_error("input conditional points");
   forced.push_back(c);fresh[f].push_back(x);rows[f].push_back(x);known_positive.insert(I.ids[c]);
  }
  if(points.gcount()||!points.eof())throw runtime_error("input points size");
  for(auto&row:rows)sort(row.begin(),row.end());
 }
 bool link(int k,int l){
  k=root(k);l=root(l);if(k==l)return true;int v=val(k)|val(l);
  if(v==3)return false;
  if(rank[k]<rank[l])swap(k,l);if(rank[k]==rank[l])++rank[k];
  parent[l]=k;state[k]=v;return true;
 }
 bool anchored(int f,int x,const vector<int>&dirs){
  for(int a:dirs)for(int b:{a,negv[a]}){
    int y=plus3(x,b),s=signs[a],z=sub3(s,plus3(x,y));if(y>=z)continue;
    int k=I.ids[f*N+y],l=I.ids[f*N+z];if(root(k)==root(l))continue;
    events<<"L "<<f<<' '<<x<<' '<<y<<' '<<z<<' '<<a<<' '<<s<<'\n';++derived_lines;
    if(!link(k,l)){events<<"X line\n";return false;}
  }return true;
 }
 bool catch_up(){
  while(true){
   unordered_set<int> newly;
   for(auto&it:rank){int k=it.first;if(!I.base[k]&&!known_positive.count(k)&&val(k)==1)newly.insert(k);}
   if(newly.empty())return true;
   vector<int>wave;for(int c=0;c<F*N;++c)if(newly.count(I.ids[c])){
     int f=c/N,x=c%N;rows[f].push_back(x);fresh[f].push_back(x);wave.push_back(c);forced.push_back(c);
   }
   known_positive.insert(newly.begin(),newly.end());last_new.insert(last_new.end(),wave.begin(),wave.end());
   for(int c:wave)if(!anchored(c/N,c%N,ds)||!anchored(c/N,c%N,I.roots))return false;
   for(auto&row:rows)sort(row.begin(),row.end());
  }
 }
 bool perform(int f,int g,int shift,const Row&shared){
  bool useful=false;for(int x=0;x<N&&!useful;++x)if(root(I.ids[f*N+x])!=root(I.ids[g*N+sub3(x,shift)]))useful=true;
  if(!useful)return false;
  events<<"P "<<f<<' '<<g<<' '<<shift<<' '<<shared.size();for(int x:shared)events<<' '<<x;events<<'\n';
  for(int x=0;x<N;++x){int y=sub3(x,shift),p=I.ids[f*N+x],q=I.ids[g*N+y];if(root(p)==root(q))continue;
   ++plane_links;if(!link(p,q)){events<<"X plane "<<x<<'\n';fail=true;break;}
  }
  if(!fail&&!catch_up())fail=true;
  events.flush();return true;
 }
 struct GeometricEquality{int f,g,s;Row points;};
 vector<GeometricEquality> candidates; set<array<int,3>> distinct;
 bool add_equation(int f,int g,int s,Row shared,const string&reason){
  if(g<f||(g==f&&negv[s]<s)){swap(f,g);for(int&x:shared)x=sub3(x,s);s=negv[s];}
  if(distinct.insert({f,g,s}).second)candidates.push_back({f,g,s,shared});
  return false;
 }
 int all(){
  size_t before=forced.size();candidates.clear();scan();int useful=0;
  for(auto&e:candidates){if(perform(e.f,e.g,e.s,e.points))++useful;if(fail)break;}
  return useful;
 }
 vector<uint8_t> projected(){
  vector<uint8_t> mask=I.mask;
  for(int f=0;f<F;++f){
   const auto &pts=rows[f]; vector<int> exterior;
   for(int z=0;z<N;++z)if(status(f,z)==2)exterior.push_back(z);
   for(int i=0;i<(int)pts.size();++i)for(int j=i+1;j<(int)pts.size();++j){
    int x=pts[i],y=pts[j],xy=plus3(x,y),d=axis(x,y);
    for(int z:exterior){int t=plus3(xy,z);
     for(int a:{d,axis(x,z),axis(y,z)}){int b=a*N+t;mask[b>>3]|=uint8_t(1u<<(b&7));}
    }
   }
  }
  return mask;
 }
 void experiment(){
  begin_trace();
  auto initial=projected();int original=0,before=0,after=0;
  for(auto v:I.mask)original+=__builtin_popcount(v);
  for(auto v:initial)before+=__builtin_popcount(v);
  int np=0;
  for(int j=0;j<12&&!fail;++j){int old=forced.size(),v=all();np+=v;if(!v||int(forced.size())==old)break;}
  if(fail){cout<<t<<" conditional conflict, see signed proof "<<endl;return;}
  auto final=projected();
  for(auto v:final)after+=__builtin_popcount(v);
  ofstream out("projected-plane-"+to_string(t)+".bin",ios::binary);out.write((char*)final.data(),final.size());out.close();
  ofstream diff("projected-new-"+to_string(t)+".bin",ios::binary);
  for(size_t i=0;i<final.size();++i){if(initial[i]&~final[i])throw runtime_error("nonmonotone plane projection");char b=final[i]^initial[i];diff.put(b);}diff.close();
  int least=N+1,where=-1;vector<int> domain;
  for(int a=1;a<N;++a){if(rep(a)!=a||signs[a]>=0)continue;int count=0;for(int v=0;v<N;++v){int k=a*N+v;if(!(final[k>>3]&(1u<<(k&7))))++count;}
   if(count<least){least=count;where=a;}}
  cout<<t<<" plane-identifications "<<np<<" base "<<original<<" first-closure "<<before<<" equality-closure "<<after<<" additional forbiddens "<<after-before<<" smallest unknown domain "<<where<<" "<<least<<endl;
 }
 bool inspect(int f,int g,int shift,const Row&target,int d,int s){
  const auto&A=rows[f];Row B,shared;
  for(int x:rows[g])B.push_back(plus3(x,shift));sort(B.begin(),B.end());
  set_intersection(A.begin(),A.end(),B.begin(),B.end(),back_inserter(shared));if(shared.size()<3)throw runtime_error("triangle");
  if(shared.size()>=4){shared.resize(4);return add_equation(f,g,shift,shared,"four-shared");}
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){int x=shared[i],y=shared[j],z=shared[3-i-j],k=axis(x,y);
   if(signs[k]>=0&&signs[k]!=plus3(x,plus3(y,z))){return add_equation(f,g,shift,{x,y,z},"noncollinear");}}
  return false;
 }
 bool scan(){
  if(forced.empty())return false;
  unordered_map<int,Row> lookup;
  auto key=[](int x,int y,int z){int a=sub3(y,x),b=sub3(z,x);if(a>b)swap(a,b);return a*N+b;};
  for(int f=0;f<F;++f){const auto&A=rows[f];for(int i=0;i<(int)A.size();++i)for(int j=i+1;j<(int)A.size();++j)for(int k=j+1;k<(int)A.size();++k){
   int a=A[i],b=A[j],c=A[k];lookup[key(a,b,c)].push_back(f*N+a);lookup[key(b,c,a)].push_back(f*N+b);lookup[key(c,a,b)].push_back(f*N+c);
  }}
  for(int f=0;f<F;++f){unordered_set<int> seen;const auto&A=rows[f];for(int a:fresh[f])for(int j=0;j<(int)A.size();++j)for(int k=j+1;k<(int)A.size();++k){
   int b=A[j],c=A[k];if(a==b||a==c)continue;
   int sum=plus3(a,plus3(b,c)),d=-1;bool contradiction=false;
   for(int u:{axis(a,b),axis(b,c),axis(a,c)}){if(signs[u]>=0&&signs[u]!=sum)contradiction=true;if(blocked(u,sum)&&(d<0||u<d))d=u;}
   
   for(int q:lookup[key(a,b,c)]){int g=q/N,h=sub3(a,q%N);if(g==f&&!h)continue;int pair=g*N+h;if(!seen.insert(pair).second)continue;
    if(inspect(f,g,h,{a,b,c},d,sum))return true;}
  }}
  return false;
 }
};
int main(int argc,char**argv){
 for(int a=0;a<81;++a)for(int b=0;b<81;++b){int v=0;for(int p=1;p<81;p*=3)v+=((a/p+b/p)%3)*p;low[a][b]=v;}
 for(int i=0;i<N;++i)negv[i]=plus3(i,i);
 Input input;
 for(int i=1;i<argc;++i){Search search(input,stoi(argv[i]));search.experiment();}
}
