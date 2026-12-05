// Deduce unary impossibilities over the validated plane-membership equivalences.
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int V=2187,F=3481,M=F*V;
using Triple=array<uint16_t,3>;
struct Implication{int src,dst;uint16_t f,x,y,z;};
template<class T> vector<T> read_exact(const char* path,int n){
 ifstream in(path,ios::binary);vector<T> out(n);in.read(reinterpret_cast<char*>(out.data()),n*sizeof(T));if(!in||in.get()!=EOF)throw runtime_error("binary size mismatch");return out;
}
int main(int argc,char**argv){
 if(argc!=5&&argc!=6){cerr<<"usage: bare-implication groups statuses triples.txt proof.txt\n";return 2;}
 auto key=read_exact<int32_t>(argv[1],M);auto raw=read_exact<uint8_t>(argv[2],M);vector<uint8_t> state(M,0);
 for(int i=0;i<M;i++){if(key[i]>i||key[i]<0||key[key[i]]!=key[i]||raw[i]!=raw[key[i]])throw runtime_error("bad canonical equivalence");state[key[i]]=raw[i];}
 ifstream input(argv[3]);int nl,na;input>>nl>>na;if(nl!=79461||na!=174960)throw runtime_error("wrong triple families");
 vector<Triple> L(nl),A(na);
 for(auto* family:{&L,&A})for(auto& t:*family)input>>t[0]>>t[1]>>t[2];
 if(!input)throw runtime_error("truncated triples");
 ofstream proof(argv[4]);vector<Implication> arcs;long long total=0,affine=0,propagated=0;
 auto exclude=[&](int c,char rule,int f,int x,int y,int z){
   if(state[c]==1)throw runtime_error("required class contradicted "+to_string(c));
   if(state[c]==2)return false;
   state[c]=2;++total;proof<<rule<<" "<<c<<" "<<f<<" "<<x<<" "<<y<<" "<<z<<"\n";return true;
 };
 if(argc==6){
  ifstream p1(argv[5]);int nminus,narcs;p1>>nminus>>narcs;
  if(nminus!=142||narcs!=1714)throw runtime_error("changed mandatory-plane record");
  auto shifted=[&](int x){int s=0,b=892;for(int p=1;p<V;p*=3){s+=p*((x%3+b%3)%3);x/=3;b/=3;}return key[2*V+s];};
  for(int i=0;i<nminus;++i){int x;p1>>x;exclude(shifted(x),'P',2,x,0,0);}
  for(int i=0;i<narcs;++i){int x,z;p1>>x>>z;int u=shifted(x),v=shifted(z);
   if(u!=v)arcs.push_back({u,v,65535,(uint16_t)x,(uint16_t)z,0});
  }
  if(!p1)throw runtime_error("truncated mandatory-plane record");
 }
 for(int f=0;f<F;f++){
  const int* row=key.data()+f*V;
  for(const auto& t:A){int a=row[t[0]],b=row[t[1]],c=row[t[2]];
   if(state[a]==2||state[b]==2||state[c]==2)continue;
   int u=-1;
   for(int k:{a,b,c})if(state[k]!=1){if(u<0)u=k;else if(u!=k){u=-2;break;}}
   if(u==-1)throw runtime_error("three required affine points");
   if(u>=0)affine+=exclude(u,'A',f,t[0],t[1],t[2]);
  }
  for(const auto&t:L){int u=row[t[0]],v=row[t[1]],w=row[t[2]];
   if(u==v&&v==w)continue;
   int a,b,x,y,z;
   if(u==v){a=u;b=w;x=t[0];y=t[1];z=t[2];}
   else if(u==w){a=u;b=v;x=t[0];y=t[2];z=t[1];}
   else if(v==w){a=v;b=u;x=t[1];y=t[2];z=t[0];}
   else continue;
   if(state[a]==2||state[b]==1)continue;
   if(state[a]==1)throw runtime_error("new required point to inspect");
   if(state[b]==2)propagated+=exclude(a,'L',f,x,y,z);
   else arcs.push_back({a,b,(uint16_t)f,(uint16_t)x,(uint16_t)y,(uint16_t)z});
  }
 }
 bool changed;
 do{changed=false;
  for(const auto&e:arcs)if(state[e.dst]==2&&!state[e.src])
   if(exclude(e.src,e.f==65535?'J':'L',e.f==65535?2:e.f,e.x,e.y,e.z)){changed=true;++propagated;}
 }while(changed);
 ofstream result(string(argv[4])+".bin",ios::binary);long long outside=0;
 for(int v:key){uint8_t s=state[v];result.put(static_cast<char>(s));outside+=s==2;}
 cerr<<"new false classes "<<total<<" affine "<<affine<<" line implication "<<propagated<<" stored unknown arcs "<<arcs.size()<<" rejected cells "<<outside<<"\n";
}
