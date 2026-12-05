// Independent reconstruction of conditional pencil equivalences among the 3,481 mandatory fragment planes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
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
struct obstruction { string kind; int axis; int total; Vec witnesses; };
int run_stage(int argc,char**argv){
 if(argc!=6)throw runtime_error("usage: program geometry.bin labels.bin class-flags.bin signed-hosts.txt output-prefix");
 const string out=argv[5];auto K=bin<uint32_t>(argv[2],V);auto prior=bin<uint8_t>(argv[3],V);
 ifstream in(argv[1],ios::binary);array<int16_t,N>D;array<uint8_t,N>ns;in.read((char*)D.data(),2*N);in.read((char*)ns.data(),N);
 vector<Vec>X(F);for(auto& b:X){uint16_t n;in.read((char*)&n,2);if(n<4||n>27)throw runtime_error("source fragment");
  for(int j=0;j<n;j++){uint16_t z;in.read((char*)&z,2);b.push_back(z);}}
 if(!in||in.peek()!=EOF)throw runtime_error("geometry");
 vector<uint16_t> table(N*N);Vec neg(N),rep(N);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)table[N*x+y]=(x+y)%3+3*table[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)table[N*x+y];};for(int d=0;d<N;d++){neg[d]=add(d,d);rep[d]=min(d,neg[d]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};



 vector<Vec> spaces;ifstream hfile(argv[4]);int host_id,host_support;
 while(hfile>>host_support>>host_id){Vec H{0};for(int j=0;j<13;j++){int d,t;hfile>>d>>t;if(!hfile||(D[d]>=0&&D[d]!=t)||rep[d]!=d)throw runtime_error("incompatible fixed host");D[d]=D[neg[d]]=t;H.push_back(d);H.push_back(neg[d]);}spaces.push_back(H);}
 for(int f=0;f<F;f++){X[f].clear();if(f==2)continue;for(int x=0;x<N;x++)if(prior[K[N*f+x]]==1)X[f].push_back(x);}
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
 for(const auto& H:spaces)if(find(H.begin(),H.end(),d)!=H.end()&&find(H.begin(),H.end(),L[2])!=H.end()){int base=-1;for(int x:H)if(!on(x)){if(base==-1)base=x;else pencil.join(x,base);}}
 vector<Vec> blocks;while(true){map<int,Vec> parts;for(int x=0;x<N;x++)if(!on(x))parts[pencil.root(x)].push_back(x);
  blocks.clear();for(auto& [k,b]:parts){if(b.size()>24)throw obstruction{"pencil_capacity",d,t,b};if(b.size()>1)blocks.push_back(b);}
  bool changed=false;for(auto& b:blocks)for(size_t i=1;i<b.size();i++)for(size_t j=0;j<i;j++){int x=b[i],y=b[j],s=D[sub(x,y)];if(s<0)continue;int z=sub(s,add(x,y));if(!on(z))changed=pencil.join(x,z)||changed;}if(!changed)break;}
 // Every outside point in a component has equal membership in a fragment
 // plane containing two points of the indicated line.
 for(auto [f,w,q]:owners)for(auto& b:blocks){int c=K[N*f+sub(b[0],w)];for(int z:b)merge(c,K[N*f+sub(z,w)]);}
 map<int,vector<array<int,3>>> same;for(auto o:owners)same[pencil.root(o[2])].push_back(o);
 for(auto& [k,grp]:same){const auto [f,w,q]=grp[0];for(size_t j=1;j<grp.size();j++){auto [h,v,p]=grp[j];for(int z=0;z<N;z++)merge(K[N*f+sub(z,w)],K[N*h+sub(z,v)]);}}
 for(size_t i=1;i<owners.size();i++)for(size_t j=0;j<i;j++){auto [f,w,q]=owners[i];auto [h,v,p]=owners[j];if(pencil.root(q)!=pencil.root(p))merge(K[N*f+sub(p,w)],K[N*h+sub(q,v)]);}
 }

 vector<uint8_t> labels(V),physical(V);Vec rootsColumn(V);for(int c=0;c<V;c++)if(prior[c]){int a=global.root(c);labels[a]|=prior[c];if(labels[a]==3)throw obstruction{"opposite_incidence_classes",-1,-1,{a,c}};}
 // Within each compulsory fragment plane, a known line through two interior
 // points forces its third; no plane has more than 27 points. If a translate
 // of the newly fixed vector host meets it noncollinearly, they coincide.
 for(int i=0;i<V;i++)rootsColumn[i]=global.root(K[i]);
 array<int,N> coset;coset.fill(-1);
 const Vec& chosen=spaces.back();
 for(int x=0;x<N;x++)if(coset[x]<0)for(int h:chosen)coset[add(x,h)]=x;
 bool changed=true;
 int new_labels=0;
 auto mark=[&](int f,int x,int status,const string& reason){
   int j=rootsColumn[N*f+x];
   if(labels[j]&&labels[j]!=status)throw obstruction{reason,-1,-1,{f,x,labels[j],status}};
   if(!labels[j]){labels[j]=status;changed=true;new_labels++;}
 };
 while(changed){
   changed=false;
   for(int f=0;f<F;f++){
     if(f==2)continue;
     Vec inside;array<uint8_t,N> have{};
     for(int x=0;x<N;x++)if(labels[rootsColumn[f*N+x]]==1){inside.push_back(x);have[x]=1;}
     for(size_t j=1;j<inside.size();j++)for(size_t i=0;i<j;i++){
       int x=inside[i],y=inside[j],t=D[sub(x,y)];if(t<0)continue;
       int z=sub(t,add(x,y));if(have[z])continue;
       mark(f,z,1,"known_pair_third");have[z]=1;inside.push_back(z);
     }
     if(inside.size()>27)throw obstruction{"plane_over_capacity",-1,-1,{f,(int)inside.size()}};
     map<int,Vec> parts;for(int x:inside)parts[coset[x]].push_back(x);
     for(const auto& [c,U]:parts){
       if(U.size()<3)continue;
       int required=D[sub(U[0],U[1])];
       if(required<0)throw runtime_error("unassigned difference in complete host");
       int z=sub(required,add(U[0],U[1]));
       if(U.size()==3&&U[2]==z)continue;
       if(U.size()!=inside.size())throw obstruction{"noncollinear_vector_intersection",-1,-1,{f,c}};
       for(int h:chosen){int x=add(c,h);mark(f,x,1,"vector_coset_contains");if(!have[x]){inside.push_back(x);have[x]=1;}}
     }
     if(inside.size()==27)for(int x=0;x<N;x++)if(!have[x])mark(f,x,2,"complete_plane_exterior");
   }
 }
 long long positive=0,exterior=0;for(int i=0;i<V;i++){int c=global.root(K[i]);rootsColumn[i]=c;if(i/N==2)continue;physical[i]=labels[c];if(physical[i]==1)positive++;if(physical[i]==2)exterior++;}
 save(out+"-keys.bin",rootsColumn);save(out+"-flags.bin",labels);save(out+"-physical.bin",physical);
 cout<<"{\"new_forced_labels\":"<<new_labels<<",\"pencils\":"<<count<<",\"merges\":"<<merges<<",\"positive\":"<<positive<<",\"exterior\":"<<exterior<<"}"<<endl;
 return 0;
}
int main(int argc,char**argv){
 try{return run_stage(argc,argv);}catch(const obstruction& e){
   cout<<"{\"contradiction\":\""<<e.kind<<"\",\"axis\":"<<e.axis<<",\"sum\":"<<e.total<<",\"witnesses\":[";
   for(size_t i=0;i<e.witnesses.size();i++){if(i)cout<<',';cout<<e.witnesses[i];}
   cout<<"]}"<<endl;return 0;
 }
}
