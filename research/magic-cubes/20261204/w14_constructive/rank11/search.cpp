#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int rankN=11,dim=8,classes=6561;
struct Point {int x=-1,y=0;};
struct Node {int parent=0,generator=0,cls=0,out=-1,tors=0,power=1;};
struct Prime {
 int p;array<Point,12> basis;vector<int> inv;vector<uint8_t> character;
 Point add(Point a,Point b)const{
  if(a.x<0)return b;if(b.x<0)return a;
  int slope;
  if(a.x==b.x){
   if((a.y+b.y)%p==0)return {};
   slope=3LL*a.x%p*a.x%p*inv[2*a.y%p]%p;
  }else slope=(int64_t)(b.y-a.y+p)*inv[(b.x-a.x+p)%p]%p;
  int x=((int64_t)slope*slope+2*p-a.x-b.x)%p;
  return {x,int(((int64_t)slope*(a.x-x+p)+p-a.y)%p)};
 }
 Point neg(Point a)const{return a.x<0?a:Point{a.x,(p-a.y)%p};}
 void prepare(){
  inv.resize(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-int64_t(p/i)*inv[p%i]%p;
  character.assign(p,3);for(int i=1;i<p;i++)character[(int64_t)i*i%p*i%p]=0;
  int g=2;while(character[g]==0)g++;
  int g2=int64_t(g)*g%p;
  for(int i=1;i<p;i++)if(character[i]==0){character[int64_t(g)*i%p]=1;character[int64_t(g2)*i%p]=2;}
 }
};
int sumcode(int a,int b,int sign){
 int v=0,n=1;
 for(int j=0;j<dim;j++){v+=n*((a%3+sign*(b%3)+3)%3);n*=3;a/=3;b/=3;}
 return v;
}
int main(int argc,char**argv){
 if(argc<3||argc>5)return 1;
 bool exporting=argc>=4&&string(argv[argc-1]).starts_with("export=");int modeargc=argc-int(exporting);
 ifstream src(argv[1]);int ng,nd,np;src>>ng>>nd>>np;if(ng!=rankN||nd!=dim)throw runtime_error("wrong model");
 array<int,12> dirs{};
 for(int& u:dirs){int v,n=1;for(int j=0;j<dim;j++){src>>v;u+=n*v;n*=3;}}
 vector<Prime> primes(np);for(auto& q:primes){src>>q.p;for(auto& B:q.basis)src>>B.x>>B.y;}
 if(!src)throw runtime_error("invalid input");
 array<array<uint16_t,22>,classes> jump;array<int16_t,classes> tors;vector<vector<int>> groups(classes);
 int nr=0;
 for(int i=0;i<classes;i++){
  for(int j=0;j<11;j++)for(int s=0;s<2;s++)jump[i][2*j+s]=sumcode(i,dirs[j],s?-1:1);
  int can=classes+1;
  for(int k=-1;k<=1;k++){int v=sumcode(i,dirs[11],k);can=min({can,v,sumcode(0,v,-1)});}
  tors[i]=9;for(int k=-1;k<=1;k++)if(sumcode(i,dirs[11],k)==can)tors[i]=k;
  nr+=can==i;
 }
 int h=atoi(argv[2]);vector<Node> nodes(1);int nout=0;
 auto visit=[&](auto&& self,int par,int first,int last,int remain)->void{
  if(remain==0)return;
  for(int j=first;j<rankN;j++)for(int sg=0;sg<2;sg++){
   int dir=2*j+sg;if(j==first&&last>=0&&dir!=last)continue;
   int cl=jump[nodes[par].cls][dir],tor=tors[cl],cid=nodes.size();
   Node n{par,dir,cl,-1,tor};
   if(tor!=9){n.out=nout++;groups[sumcode(cl,dirs[11],tor)].push_back(cid);}
   nodes.push_back(n);self(self,cid,j,dir,remain-1);
  }
 };
 uint64_t count=1;int maximum_power=1;
 if(modeargc==3){visit(visit,0,0,-1,h);count=nodes.size();}
 else{
  int64_t G[11][11];long double upper[11][11]={};ifstream gram(argv[3]);for(auto& row:G)for(auto& x:row)gram>>x;
  if(!gram)throw runtime_error("missing Gram matrix");
  for(int i=0;i<11;i++)for(int j=i;j<11;j++){
   long double x=G[i][j];for(int k=0;k<i;k++)x-=upper[k][i]*upper[k][j];
   upper[i][j]=i==j?sqrtl(x):x/upper[i][i];
  }
  array<int,11> coords{};int64_t bound=int64_t(h)*1000000;
  auto ellipsoid=[&](auto&& self,int i,int par,long double used)->void{
   if(i<0){
    if(par==0)return;int64_t norm=0;for(int j=0;j<11;j++)for(int k=0;k<11;k++)norm+=int64_t(coords[j])*coords[k]*G[j][k];
    if(norm>bound)return;
    count++;auto& n=nodes[par];int t=tors[n.cls];
    if(t!=9){if(n.out!=-1)throw runtime_error("duplicate vector");n.tors=t;n.out=nout++;groups[sumcode(n.cls,dirs[11],t)].push_back(par);}
    return;
   }
   long double off=0;for(int j=i+1;j<11;j++)off+=upper[i][j]*coords[j];
   long double radius=sqrtl(max(0.0L,bound-used+0.01L));
   int lo=ceill((-radius-off)/upper[i][i]-1e-9L),hi=floorl((radius-off)/upper[i][i]+1e-9L);
   for(int v=lo;v<=hi;v++){
    int q=par;coords[i]=v;
    if(v){int dir=2*i+(v<0),cls=nodes[par].cls;for(int j=0;j<abs(v)%3;j++)cls=jump[cls][dir];
     q=nodes.size();nodes.push_back({par,dir,cls,-1,0,abs(v)});maximum_power=max(maximum_power,abs(v));}
    auto w=off+upper[i][i]*v;self(self,i-1,q,used+w*w);
   }
  };
  ellipsoid(ellipsoid,10,0,0);
 }

 vector<vector<int>> ord(np,vector<int>(nout,-1));
 for(int i=0;i<np;i++){
  auto& p=primes[i];p.prepare();vector<Point> pt(nodes.size());array<Point,22> gen;
  for(int j=0;j<11;j++){gen[2*j]=p.basis[j];gen[2*j+1]=p.neg(p.basis[j]);}
  vector<array<Point,22>> multiples(maximum_power+1);multiples[1]=gen;
  for(int n=2;n<=maximum_power;n++)for(int j=0;j<22;j++)multiples[n][j]=p.add(multiples[n-1][j],gen[j]);
  auto T=p.basis[11],negT=p.neg(T);
  for(size_t k=1;k<nodes.size();k++){
   auto& n=nodes[k];Point a=p.add(pt[n.parent],multiples[n.power][n.generator]);pt[k]=a;
   if(n.out>=0){if(n.tors!=0)a=p.add(a,n.tors==1?T:negT);ord[i][n.out]=a.x<0?-1:a.y;}
  }
  vector<int>().swap(p.inv);
 }
 if(exporting){
  ofstream f(string(argv[argc-1]).substr(7),ios::binary);
  auto put32=[&](uint32_t a){f.write(reinterpret_cast<char*>(&a),4);};
  put32(np);put32(nout);put32(classes);
  for(auto& q:primes){put32(q.p);put32(q.basis[11].y);}
  for(int c=0;c<classes;c++){
   put32(groups[c].size());
   for(int id:groups[c]){
    array<int8_t,12> co{};co[11]=nodes[id].tors;
    int i=id;while(i){int g=nodes[i].generator;co[g/2]+=(g%2?-1:1)*nodes[i].power;i=nodes[i].parent;}
    f.write(reinterpret_cast<char*>(co.data()),12);
    for(int j=0;j<np;j++){int16_t a=ord[j][nodes[id].out];f.write(reinterpret_cast<char*>(&a),2);}
   }
  }
  if(!f)throw runtime_error("cannot export modular points");
  cerr<<"exported coset points "<<nout<<" primes "<<np<<"\n";return 0;
 }
 auto writevec=[&](int id){array<int,11> co{};int t=nodes[id].tors;while(id){int j=nodes[id].generator;co[j/2]+=(j%2?-1:1)*nodes[id].power;id=nodes[id].parent;}for(int v:co)cout<<' '<<v;cout<<' '<<t;};
 int ncl=0,clmax=0,minvalid=np,nmatch=0,ntrip=0;uint64_t pairs=0;
 constexpr int initial=7,total=25;constexpr int tags=2187;
 for(int cls=0;cls<classes;cls++){
  auto& ids=groups[cls];int n=ids.size();if(n<2)continue;
  ncl++;clmax=max(clmax,n);pairs+=uint64_t(n)*(n-1);
  vector<vector<int>> yy(np,vector<int>(n));vector<vector<uint8_t>> eligible(np,vector<uint8_t>(n,1));vector<int> scratch;
  for(int i=0;i<np;i++){
   auto& row=yy[i];for(int j=0;j<n;j++)row[j]=ord[i][nodes[ids[j]].out];
   if(find(row.begin(),row.end(),-1)!=row.end()){fill(eligible[i].begin(),eligible[i].end(),0);continue;}
   scratch=row;sort(scratch.begin(),scratch.end());
   for(int j=0;j<n;j++)if(binary_search(scratch.begin(),scratch.end(),row[j])){
    auto v=equal_range(scratch.begin(),scratch.end(),row[j]);eligible[i][j]=v.second-v.first==1;
   }
  }
  vector<int> sig(n),heads(tags,-1),next(n);vector<uint32_t> tail(n);
  for(int j=0;j<n;j++){
   array<int,total> tap;int k=0;
   for(int i=0;i<np&&k<total;i++)if(eligible[i][j])tap[k++]=i;
   minvalid=min(minvalid,k);if(k!=total)throw runtime_error("too few good character primes for pivot");
   fill(sig.begin(),sig.end(),0);
   for(int z=0;z<initial;z++){int i=tap[z],p=primes[i].p,base=yy[i][j];auto& ch=primes[i].character;auto& y=yy[i];
    for(int a=0;a<n;a++){int v=y[a]-base;if(v<0)v+=p;sig[a]=3*sig[a]+(a==j?0:ch[v]);}
   }
   fill(heads.begin(),heads.end(),-1);
   for(int a=0;a<n;a++)if(a!=j){int h=sig[a];next[a]=heads[h];heads[h]=a;}
   for(int a=0;a<n;a++)if(a!=j&&(next[a]>=0||heads[sig[a]]!=a)){
    uint32_t h=0;for(int z=initial;z<total;z++){int i=tap[z],v=yy[i][a]-yy[i][j];if(v<0)v+=primes[i].p;h=3*h+primes[i].character[v];}tail[a]=h;
   }
   for(int a=0;a<n;a++)if(a!=j)for(int b=next[a];b>=0;b=next[b])if(tail[a]==tail[b]){
    cout<<"pair "<<cls;writevec(ids[j]);writevec(ids[a]);writevec(ids[b]);cout<<'\n';nmatch++;
    for(int c=next[b];c>=0;c=next[c])if(tail[c]==tail[a]){cout<<"triple "<<cls;writevec(ids[j]);writevec(ids[a]);writevec(ids[b]);writevec(ids[c]);cout<<'\n';ntrip++;}
   }
  }
 }
 cerr<<(modeargc==3?"radius ":"rounded Gram bound / 1e6 ")<<h<<" free points including zero "<<count<<" representative nonflex points "<<nout<<" total class orbits "<<nr<<" searched orbits with at least two points "<<ncl<<" largest group "<<clmax<<" ordered differences "<<pairs<<" character primes per pivot "<<minvalid<<" pair hits "<<nmatch<<" triple hits "<<ntrip<<'\n';
}
