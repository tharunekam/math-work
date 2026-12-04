#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using L=array<int,3>;using Q=array<int,6>;using C=array<int,10>;const int p=1009;
template<size_t N> array<int,N> add(array<int,N>a,const array<int,N>&b,int k=1){for(int i=0;i<N;++i)a[i]+=k*b[i];return a;}
template<size_t N> array<int,N> sc(array<int,N>a,int k){for(auto&v:a)v*=k;return a;}
int qi[3][3],ci[3][3][3],inv[p];array<array<int,2>,6> qp;array<array<int,3>,10> cp;
Q prod(L a,L b){Q r{};for(int i=0;i<3;++i)for(int j=0;j<3;++j)r[qi[i][j]]+=a[i]*b[j];return r;}
C prod(L a,Q b){C r{};for(int i=0;i<3;++i)for(int j=0;j<6;++j)r[ci[i][qp[j][0]][qp[j][1]]]+=a[i]*b[j];return r;}
int mod(int u){u%=p;return u<0?u+p:u;}
struct Basis{
  int rank=0;array<C,10> rows{};array<bool,10> used{};
  bool insert(C a){for(auto&v:a)v=mod(v);for(int i=0;i<10;++i)if(a[i]){
    if(!used[i]){used[i]=true;++rank;for(int j=i;j<10;++j)rows[i][j]=a[j]*inv[a[i]]%p;return true;}
    int c=a[i];for(int j=i;j<10;++j)a[j]=mod(a[j]-c*rows[i][j]);}return false;}
};
L labels[4]{};vector<Q> qmons;
struct Geom{array<L,3>s,r;L d,t,h,l;};
Geom data(const string&w){Geom g;for(int i=0;i<3;++i){L a=labels[w[i]-'0'],b=labels[w[3+i]-'0'],c=labels[w[6+i]-'0'];
  g.s[i]=add(a,b,-1);g.r[i]=add(add(a,b),c,-2);}
  g.d=add(g.s[1],g.s[0],-1);g.t=add(g.r[1],g.r[0],-1);g.h=add(add(sc(g.r[2],2),g.r[0],-1),g.r[1],-1);
  g.l=add(add(add(sc(g.s[2],2),g.s[0],-1),g.s[1],-1),g.t);return g;}
struct Point{L z;C mon;int eqmask;};vector<Point> pts;vector<int> covers;
void init(){
 inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-(p/i)*inv[p%i]%p;
 for(int i=0;i<3;++i)labels[i+1][i]=1;
 int j=0,k=0;for(int a=0;a<3;++a)for(int b=a;b<3;++b){qi[a][b]=qi[b][a]=j;qp[j++]={a,b};
   for(int c=b;c<3;++c){array<int,3> t{a,b,c};cp[k]=t;do{ci[t[0]][t[1]][t[2]]=k;}while(next_permutation(t.begin(),t.end()));++k;}}
 for(int i=0;i<6;++i){Q a{};a[i]=1;qmons.push_back(a);}
 for(int a=-3;a<=3;++a)for(int b=-3;b<=3;++b)for(int c=-3;c<=3;++c){
   if(a<0||(a==0&&b<0)||(a==0&&b==0&&c<=0)||gcd(gcd(abs(a),abs(b)),abs(c))!=1)continue;
   array<int,4>z{0,a,b,c};int m=0,k=0;for(int i=0;i<4;++i)for(int j=0;j<i;++j){if(z[i]==z[j])m|=1<<k;++k;}
   if(!m)continue;
   Point t;t.z={a,b,c};t.eqmask=m;for(int i=0;i<10;++i)t.mon[i]=t.z[cp[i][0]]*t.z[cp[i][1]]*t.z[cp[i][2]];
   pts.push_back(t);}
 for(int m=1;m<64;++m)if(__builtin_popcount(unsigned(m))<=3)covers.push_back(m);
}
vector<C> constraints(const string&w){
 auto a=data(w.substr(0,9)),b=data(w.substr(9,9)),c=data(w.substr(18,9));vector<C> res;
 for(const auto*g:{&a,&b,&c})for(auto q:qmons)res.push_back(prod(g->l,q));
 for(const auto*g:{&b,&c}){
   auto h=add(prod(a.h,g->d),prod(g->h,a.d),-1);
   for(int k=1;k<4;++k)res.push_back(prod(labels[k],h));
   res.push_back(add(prod(a.h,add(prod(a.d,a.d),prod(g->d,g->d),-1)),prod(a.d,add(prod(a.t,a.t),prod(g->t,g->t),-1))));
 }
 // For a pair of BC cells colored alike, subtract the squared coordinates
 // reconstructed by trilateration against triangle A. The translation
 // offset in every y-coordinate cancels.
 array<C,4> first{};bool seen[4]{};
 for(int i=0;i<3;++i)for(int j=0;j<3;++j){L s=add(a.s[i],b.s[j],-1),r=add(a.r[i],b.r[j],-1);
   auto f=add(prod(a.h,prod(s,s)),prod(a.d,prod(r,r)));
   int k=w[18+3*i+j]-'0';if(seen[k])res.push_back(add(f,first[k],-1));else{first[k]=f;seen[k]=true;}}
 return res;
}
string transpose(const string&w){string s=w;for(int i=0;i<3;++i)for(int j=0;j<3;++j)s[3*i+j]=w[3*j+i];return s;}
int main(int argc,char**argv){
 init();ifstream in(argv[1]);ofstream out(argv[2]);string w;map<pair<int,int>,int> counts;int done=0,pending=0;
 while(in>>w){
   string ab=w.substr(0,9),ac=w.substr(9,9),bc=w.substr(18,9);
   auto g=constraints(w); auto g2=constraints(transpose(ab)+bc+ac),g3=constraints(transpose(ac)+transpose(bc)+ab);
   g.insert(g.end(),g2.begin(),g2.end());g.insert(g.end(),g3.begin(),g3.end());Basis rows,known;
   for(auto v:g)if(rows.insert(v)&&rows.rank==10)break;
   if(rows.rank==10){++counts[{10,0}];++done;continue;}
   vector<int> masks;
   for(const auto&t:pts){bool ok=true;for(auto v:g)if(inner_product(v.begin(),v.end(),t.mon.begin(),0)!=0){ok=false;break;}
     if(ok){masks.push_back(t.eqmask);known.insert(t.mon);}}
   ++counts[{rows.rank,known.rank}];bool excluded=false;
   if(rows.rank+known.rank==10)for(auto cover:covers){bool legal=true;for(int m:masks)if(!(m&cover)){legal=false;break;}
     if(legal){excluded=true;break;}}
   if(excluded){++done;continue;}out<<w<<"\n";++pending;
 }
 cout<<"excluded "<<done<<" residual "<<pending<<"\n";for(auto [s,n]:counts)cout<<s.first<<","<<s.second<<" "<<n<<"\n";
}
