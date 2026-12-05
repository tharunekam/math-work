// Project the 43 line pencils of the unique D(1297)=1996 vector host to
// conditional equalities among the sample's 3,481 nonvector fragment planes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481,V=F*N;
using Vec=vector<int>;
template<class T> vector<T> bin(const string& fn,int n){vector<T>x(n);ifstream in(fn,ios::binary);in.read((char*)x.data(),x.size()*sizeof(T));if(!in||in.peek()!=EOF)throw runtime_error(fn);return x;}
template<class T> void save(const string& fn,const vector<T>&a){ofstream out(fn,ios::binary);out.write((char*)a.data(),a.size()*sizeof(T));if(!out)throw runtime_error(fn);}
struct UF {Vec v;explicit UF(int size):v(size,-1){}
 int root(int x){int y=x;while(v[y]>=0)y=v[y];while(x!=y){int q=v[x];v[x]=y;x=q;}return y;}
 bool join(int x,int y){x=root(x);y=root(y);if(x==y)return false;if(v[x]>v[y])swap(x,y);v[x]+=v[y];v[y]=x;return true;}
};
int main(int argc,char**argv){
 if(argc!=6&&argc!=7)throw runtime_error("usage: program geometry.bin labels.bin flags.bin mask.bin output-dir [13-entry-host.tsv]");
 const string out=argv[5];auto K=bin<uint32_t>(argv[2],V);auto prior=bin<uint8_t>(argv[3],V);auto mask=bin<uint8_t>(argv[4],(N*N+7)/8);
 ifstream in(argv[1],ios::binary);array<int16_t,N>D;array<uint8_t,N>ns;in.read((char*)D.data(),2*N);in.read((char*)ns.data(),N);
 vector<Vec>X(F);for(auto& b:X){uint16_t n;in.read((char*)&n,2);if(n<4||n>27)throw runtime_error("source fragment");
  for(int j=0;j<n;j++){uint16_t z;in.read((char*)&z,2);b.push_back(z);}}
 if(!in||in.peek()!=EOF)throw runtime_error("geometry");
 vector<uint16_t> table(N*N);Vec neg(N),rep(N);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)table[N*x+y]=(x+y)%3+3*table[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)table[N*x+y];};for(int d=0;d<N;d++){neg[d]=add(d,d);rep[d]=min(d,neg[d]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};auto bit=[](auto& m,int j){return (m[j/8]>>(j%8))&1;};
 auto setbit=[](auto& m,int j){m[j/8]|=1<<(j%8);};
 map<int,int> model{{16,377},{354,377},{361,377},{377,1996},{922,0},{929,0},{942,1996},{1033,23},{1040,23},{1044,23},{1297,1996},{1313,0},{1317,0}};
 if(argc==7){model.clear();ifstream chosen(argv[6]);int d,t;while(chosen>>d>>t){if(d<=0||d>=N||rep[d]!=d||t<0||t>=N||!model.emplace(d,t).second)throw runtime_error("invalid input model");}if(!chosen.eof()||model.size()!=13)throw runtime_error("incomplete input model");}
 Vec H{0};for(auto [d,t]:model){if(D[d]>=0&&D[d]!=t)throw runtime_error("model incompatible with original");
 D[d]=D[neg[d]]=t;H.push_back(d);H.push_back(neg[d]);}
 for(int d=1;d<N;d++){if(bit(mask,N*d))ns[d]=1;if(D[d]>0)ns[rep[d]]=ns[rep[D[d]]]=1;}
 UF global(V);long long merges=0;auto merge=[&](int a,int b){if(global.join(a,b))merges++;};
 set<pair<int,int>> observed;int count=0;
 for(int d=1;d<N;d++)if(d==rep[d]&&D[d]>=0){int t=D[d];int a=t?min({d,rep[add(d,t)],rep[sub(d,t)]}):d;
 if(!observed.emplace(a,t).second)continue;count++;
 Vec L{0,d,sub(t,d)};auto on=[&](int x){return x==0||x==L[1]||x==L[2];};
 UF pencil(N);for(int x=0;x<N;x++)if(!on(x))for(int l:L){int s=D[sub(l,x)];if(s>=0){int z=sub(s,add(l,x));if(on(z))throw runtime_error("invalid join");pencil.join(x,z);}}
 vector<array<int,3>> owners;
 for(int f=0;f<F;f++){if(f==2)continue;set<int> shifts;for(int x:X[f])for(int l:L)shifts.insert(sub(l,x));
  for(int w:shifts){int pairs=0;Vec rest;for(int x:X[f]){int z=add(x,w);if(on(z))pairs++;else rest.push_back(z);}
   if(pairs<2)continue;if(rest.empty())throw runtime_error("empty fragment");for(int z:rest)pencil.join(z,rest[0]);owners.push_back({f,w,rest[0]});}}
 if(model.count(d)){int base=-1;for(int x:H)if(!on(x)){if(base==-1)base=x;else pencil.join(x,base);}}
 vector<Vec> blocks;while(true){map<int,Vec> parts;for(int x=0;x<N;x++)if(!on(x))parts[pencil.root(x)].push_back(x);
  blocks.clear();for(auto& [k,b]:parts){if(b.size()>24)throw runtime_error("pencil capacity");if(b.size()>1)blocks.push_back(b);}
  bool changed=false;for(auto& b:blocks)for(size_t i=1;i<b.size();i++)for(size_t j=0;j<i;j++){int x=b[i],y=b[j],s=D[sub(x,y)];if(s<0)continue;int z=sub(s,add(x,y));if(!on(z))changed=pencil.join(x,z)||changed;}if(!changed)break;}
 // Every outside point in a component has equal membership in a fragment
 // plane containing two points of the indicated line.
 for(auto [f,w,q]:owners)for(auto& b:blocks){int c=K[N*f+sub(b[0],w)];for(int z:b)merge(c,K[N*f+sub(z,w)]);}
 map<int,vector<array<int,3>>> same;for(auto o:owners)same[pencil.root(o[2])].push_back(o);
 for(auto& [k,grp]:same){const auto [f,w,q]=grp[0];for(size_t j=1;j<grp.size();j++){auto [h,v,p]=grp[j];for(int z=0;z<N;z++)merge(K[N*f+sub(z,w)],K[N*h+sub(z,v)]);}}
 for(size_t i=1;i<owners.size();i++)for(size_t j=0;j<i;j++){auto [f,w,q]=owners[i];auto [h,v,p]=owners[j];if(pencil.root(q)!=pencil.root(p))merge(K[N*f+sub(p,w)],K[N*h+sub(q,v)]);}
 }
 if(count!=43)throw runtime_error("uncovered line types");
 if(const char* target=getenv("W102_CONDITIONAL_GROUPS_PATH")){
  vector<uint32_t> minima(V,V),labels(V);
  for(int i=0;i<V;i++){int a=global.root(K[i]);minima[a]=min(minima[a],(uint32_t)i);}
  for(int i=0;i<V;i++)labels[i]=minima[global.root(K[i])];save(target,labels);
 }
 vector<uint8_t> flags(V),physical(V),delta(mask.size());for(int k=0;k<V;k++)if(prior[k]){int i=global.root(k);flags[i]|=prior[k];if(flags[i]==3)throw runtime_error("incidence contradiction");}
 array<long long,7> stats{};
 for(int f=0;f<F;f++){if(f==2)continue;int r=N*f;Vec pos,outside;for(int x=0;x<N;x++){int c=K[r+x],v=flags[global.root(c)];physical[r+x]=v;
 if(v==1)pos.push_back(x);if(v==2)outside.push_back(x);stats[0]+=prior[c]==1;stats[1]+=v==1;stats[2]+=prior[c]==2;stats[3]+=v==2;}
 for(size_t i=1;i<pos.size();i++)for(size_t j=0;j<i;j++){int x=pos[i],y=pos[j],d=rep[sub(x,y)];bool old=prior[K[r+x]]==1&&prior[K[r+y]]==1;
 for(int z:outside){if(old&&prior[K[r+z]]==2)continue;int s=add(x,add(y,z));if((s&&D[rep[s]]==0)||bit(mask,N*d+s)||bit(delta,N*d+s))continue;
 array<int,3> A{d,rep[sub(x,z)],rep[sub(y,z)]};bool ok=true;for(int a:A)if((!s&&ns[a])||(D[a]>=0&&D[a]!=s)||bit(mask,N*a+s))ok=false;
 if(!ok)continue;for(int a:A)if(bit(delta,N*a+s))throw runtime_error("partial signed orbit");for(int a:A)setbit(delta,N*a+s);if(s)stats[4]++;else stats[5]++;}}
 }
 for(size_t i=0;i<delta.size();i++)stats[6]+=__builtin_popcount((unsigned)delta[i]);
 string prefix=argc==7?"model-conditional":"model-1996";save(out+"/"+prefix+"-projected-flags.bin",physical);save(out+"/"+prefix+"-forbidden-sums.bin",delta);
 cout<<"{\"line_pencils\":"<<count<<",\"conditional_equivalences\":"<<merges<<",\"old_positive\":"<<stats[0]<<",\"model_positive\":"<<stats[1]<<",\"old_exterior\":"<<stats[2]<<",\"model_exterior\":"<<stats[3]<<",\"new_long_families\":"<<stats[4]<<",\"new_short_labels\":"<<stats[5]<<",\"new_conditional_cells\":"<<stats[6]<<"}\n";
}
