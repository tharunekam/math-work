#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481,V=N*F;
template<class T> vector<T> read_exact(const string& name,int size){ifstream in(name,ios::binary);vector<T>a(size);in.read((char*)a.data(),size*sizeof(T));if(!in||in.peek()!=EOF)throw runtime_error("Wrong input "+name);return a;}
struct Union{vector<int>v;explicit Union(int n):v(n,-1){}int root(int a){int x=a;while(v[x]>=0)x=v[x];while(a!=x){const int b=v[a];v[a]=x;a=b;}return x;}int merge(int a,int b){a=root(a);b=root(b);if(a==b)return a;if(v[a]>v[b])swap(a,b);v[a]+=v[b];v[b]=a;return a;}};
struct Owner{int f,s;vector<int> rest;};
struct Witness{string why;int f=-1,p=-1,c=-1,d=-1,t=-1;};
int main(int argc,char**argv){
 if(argc!=7)throw runtime_error("usage: program geometry.bin conditional-labels.bin conditional-physical.bin candidates.txt maxrounds output.jsonl");
 const int rounds=stoi(argv[5]);auto K=read_exact<uint32_t>(argv[2],V);auto mask=read_exact<uint8_t>(argv[3],V);vector<uint8_t>base_flags(V);for(int i=0;i<V;i++)if(mask[i]){base_flags[K[i]]|=mask[i];if(base_flags[K[i]]==3)throw runtime_error("Inconsistent fixed partition");}
 array<int16_t,N> bare;ifstream geom(argv[1],ios::binary);geom.read((char*)bare.data(),2*N);if(!geom)throw runtime_error("geometry");
 vector<int16_t>T(N*N);array<int,N>ng,rp;for(int x=0;x<N;x++)for(int y=0;y<N;y++)T[x*N+y]=(x+y)%3+3*T[N*(x/3)+y/3];auto add=[&](int x,int y){return int(T[x*N+y]);};for(int x=0;x<N;x++){ng[x]=add(x,x);rp[x]=min(x,ng[x]);}auto sub=[&](int x,int y){return add(x,ng[y]);};
 const map<int,int>X{{16,377},{354,377},{361,377},{377,1996},{922,0},{929,0},{942,1996},{1033,23},{1040,23},{1044,23},{1297,1996},{1313,0},{1317,0}};array<int16_t,N>fixed=bare;vector<int>H0{0};for(auto [d,t]:X){fixed[d]=fixed[ng[d]]=t;H0.push_back(d);H0.push_back(ng[d]);}
 ifstream inp(argv[4]);ofstream out(argv[6]);int id;
 while(inp>>id){array<int16_t,N>D=fixed;vector<int>H{0};for(int j=0,d,t;j<13;j++){inp>>d>>t;if(!inp||(D[d]>=0&&D[d]!=t))throw runtime_error("Invalid signed host");D[d]=D[ng[d]]=t;H.push_back(d);H.push_back(ng[d]);}
  Union global(V);vector<uint8_t>flags=base_flags;long long merges=0,marks=0;Witness bad;int pencil_d=-1,pencil_t=-1,last=0;vector<array<long long,3>> progress;
  auto flag=[&](int phys){return flags[global.root(K[phys])];};
  auto unite=[&](int a,int b,const char* reason){if(bad.f>=0||K[a]==K[b])return;int x=global.root(K[a]),y=global.root(K[b]);if(x==y)return;int f=flags[x]|flags[y];if(f==3){bad={reason,a,b,-1,pencil_d,pencil_t};return;}const int z=global.merge(x,y);flags[z]=f;merges++;};
  auto mark=[&](int cell,int val,const char* reason){int x=global.root(K[cell]);if(flags[x]&&flags[x]!=val){bad={reason,cell,-1,val,pencil_d,pencil_t};return;}if(!flags[x]){flags[x]=val;marks++;}};
  set<pair<int,int>> types;for(int d=1;d<N;d++)if(d==rp[d]&&D[d]>=0){int t=D[d];types.emplace(min({d,rp[add(d,t)],rp[sub(d,t)]}),t);}
  vector<int>c0(N,-1),c1(N,-1);for(auto [cos,Hs]:array<pair<vector<int>*,const vector<int>*>,2>{{{&c0,&H0},{&c1,&H}}})for(int x=0;x<N;x++)if((*cos)[x]<0)for(int v:*Hs)(*cos)[add(x,v)]=x;
  for(int round=0;round<rounds&&bad.f<0;round++){last=round+1;long long old_merges=merges,old_marks=marks,positive_count=0;vector<vector<int>> P(F),index(N);pencil_d=pencil_t=-1;
  for(int f=0;f<F&&bad.f<0;f++)if(f!=2){auto& row=P[f];for(int x=0;x<N;x++)if(flag(f*N+x)==1)row.push_back(x);if(row.size()>27){bad={"too_many_points",f*N,-1,int(row.size()),-1,-1};break;}
   for(size_t j=1;j<row.size()&&bad.f<0;j++)for(size_t i=0;i<j;i++){int x=row[i],y=row[j],t=D[sub(x,y)];if(t<0)continue;int z=sub(t,add(x,y));if(find(row.begin(),row.end(),z)==row.end()){mark(f*N+z,1,"known_join");if(bad.f>=0)break;row.push_back(z);if(row.size()>27){bad={"join_capacity",f*N+z,-1,int(row.size()),-1,-1};break;}}}
   if(bad.f>=0)break;for(const auto which:{0,1}){const auto& cos=which?c1:c0;const auto& hv=which?H:H0;map<int,vector<int>> bycos;for(int x:row)bycos[cos[x]].push_back(x);for(auto&[c,member]:bycos)if(member.size()>=3){int x=member[0],y=member[1],t=D[sub(x,y)];if(t<0)throw runtime_error("Missing host direction");int z=sub(t,add(x,y));bool nonlin=false;for(int q:member)if(q!=x&&q!=y&&q!=z)nonlin=true;if(!nonlin)continue;for(int pt:hv)mark(f*N+add(pt,c),1,"forced_vector_plane");if(bad.f>=0)break;for(int q:row)if(cos[q]!=c){bad={"unequal_vector_plane",f*N+q,c,which,-1,-1};break;}if(bad.f>=0)break;row.clear();for(int q:hv)row.push_back(add(c,q));break;}if(bad.f>=0)break;}
   if(bad.f>=0)break;if(row.size()==27){array<bool,N>here{};for(int x:row)here[x]=true;for(int x=0;x<N;x++)if(!here[x]){mark(f*N+x,2,"saturated_plane");if(bad.f>=0)break;}}
   positive_count+=row.size();for(int x:row)for(int y:row)if(y!=x)index[sub(y,x)].push_back(f*N+x);}
  if(bad.f>=0)break;
  // All memberships of these translated planes agree when three proved noncollinear points agree.
  map<int64_t,pair<int,int>> triple;unordered_set<uint64_t> aligned;for(int f=0;f<F&&bad.f<0;f++)for(int x:P[f])for(int y:P[f])if(y!=x)for(int z:P[f])if(z>y&&z!=x){int a=sub(y,x),b=sub(z,x),s=add(x,add(y,z));if(D[a]<0&&D[b]<0&&D[sub(y,z)]<0)continue;bool non=(D[a]>=0&&D[a]!=s)||(D[b]>=0&&D[b]!=s)||(D[sub(y,z)]>=0&&D[sub(y,z)]!=s);if(!non)continue;int64_t key=int64_t(min(a,b))*N+max(a,b);auto [it,inserted]=triple.emplace(key,make_pair(f,x));if(inserted)continue;auto [g,w]=it->second;if(g==f&&w==x)continue;int u=f,v=g,shift=sub(x,w);if(u>v){swap(u,v);shift=ng[shift];}if(u==v)shift=rp[shift];uint64_t alignment=(uint64_t(u)*F+v)*N+shift;if(!aligned.insert(alignment).second)continue;for(int j=0;j<N&&bad.f<0;j++)unite(f*N+add(j,x),g*N+add(j,w),"translated_noncollinear_triple");}
  for(auto [d,t]:types){if(bad.f>=0)break;pencil_d=d;pencil_t=t;array<int,3>L{0,d,sub(t,d)};auto on=[&](int v){return v==L[0]||v==L[1]||v==L[2];};Union U(N);vector<Owner>owners;set<int>seen;for(int j=1;j<3;j++)for(int i=0;i<j;i++)for(int packed:index[sub(L[j],L[i])]){int f=packed/N,x=packed%N,s=sub(L[i],x),key=f*N+s;if(!seen.insert(key).second)continue;Owner o{f,s,{}};for(int q:P[f]){int y=add(q,s);if(!on(y))o.rest.push_back(y);}if(o.rest.empty())throw runtime_error("Empty owner");for(int y:o.rest)U.merge(o.rest[0],y);owners.push_back(move(o));}
   for(int x=0;x<N;x++)if(!on(x))for(int l:L){int s=D[sub(x,l)];if(s<0)continue;int y=sub(s,add(x,l));if(on(y))throw runtime_error("Off-line violation");U.merge(x,y);}
   for(const auto*hv:{&H0,&H})if(find(hv->begin(),hv->end(),d)!=hv->end()&&find(hv->begin(),hv->end(),L[2])!=hv->end()){int first=-1;for(int q:*hv)if(!on(q)){if(first<0)first=q;else U.merge(first,q);}}
   vector<vector<int>> blocks;for(bool changed=true;changed;){changed=false;map<int,vector<int>>parts;for(int x=0;x<N;x++)if(!on(x))parts[U.root(x)].push_back(x);blocks.clear();for(auto &[k,B]:parts)if(B.size()>1){if(B.size()>24){bad={"pencil_capacity",0,-1,int(B.size()),d,t};break;}blocks.push_back(move(B));}if(bad.f>=0)break;for(auto &B:blocks)for(size_t j=1;j<B.size();j++)for(size_t i=0;i<j;i++){int x=B[i],y=B[j],s=D[sub(x,y)];if(s<0)continue;int z=sub(s,add(x,y));if(!on(z)&&U.root(x)!=U.root(z)){U.merge(x,z);changed=true;}}}
   if(bad.f>=0)break;
   for(auto &o:owners){if(bad.f>=0)break;for(const auto&B:blocks){int a=o.f*N+sub(B[0],o.s);for(int z:B)unite(a,o.f*N+sub(z,o.s),"owner_pencil_memberships");}}
   map<int,vector<int>>same;for(size_t j=0;j<owners.size();j++)same[U.root(owners[j].rest[0])].push_back(j);
   for(auto &[k,B]:same){auto&a=owners[B[0]];for(size_t j=1;j<B.size()&&bad.f<0;j++){auto&b=owners[B[j]];for(int x=0;x<N;x++)unite(a.f*N+sub(x,a.s),b.f*N+sub(x,b.s),"same_translated_plane");}}
   for(size_t j=1;j<owners.size()&&bad.f<0;j++)for(size_t i=0;i<j;i++){auto &a=owners[i],&b=owners[j];unite(a.f*N+sub(b.rest[0],a.s),b.f*N+sub(a.rest[0],b.s),"reciprocal_plane_membership");}
  }
  progress.push_back({positive_count,merges,marks});if(merges==old_merges&&marks==old_marks)break;
  }
  out<<"{\"id\":"<<id<<",\"rounds\":"<<last<<",\"merges\":"<<merges<<",\"new_flags\":"<<marks<<",\"rejected\":"<<(bad.f>=0?"true":"false")<<",\"reason\":\""<<bad.why<<"\",\"physical_or_zero\":"<<bad.f<<",\"other_or_minus_one\":"<<bad.p<<",\"aux\":"<<bad.c<<",\"line_axis\":"<<bad.d<<",\"line_sum\":"<<bad.t<<"}"<<endl;
 }
}
