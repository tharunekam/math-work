#include <array>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
using V=array<int,7>; using M=array<V,7>;
V add(V a,V b){for(int i=0;i<7;i++)a[i]=(a[i]+b[i])%3;return a;}
V neg(V a){for(auto &x:a)x=(3-x)%3;return a;}
V scale(V a,int k){for(auto &x:a)x=x*k%3;return a;}
V applym(const M&m,V a){V r{};for(int i=0;i<7;i++)r=add(r,scale(m[i],a[i]));return r;}
M prod(const M&a,const M&b){M r{};for(int i=0;i<7;i++)r[i]=applym(a,b[i]);return r;}
M eye(){M m{};for(int i=0;i<7;i++)m[i][i]=1;return m;}
M minusm(M a,const M&b){for(int i=0;i<7;i++)a[i]=add(a[i],neg(b[i]));return a;}
V decode(int x){V a{};for(auto &v:a){v=x%3;x/=3;}return a;}
int enc(V a){int x=0;for(int i=6;i>=0;i--)x=x*3+a[i];return x;}
int normal(V a){for(int x:a)if(x)return enc(scale(a,x));return 0;}
int main(){M I=eye(),T=I;for(int i=0;i<6;i++)T[i][i+1]=1;M T2=prod(T,T),T4=prod(T2,T2),J=minusm(T4,I);vector<int> hp;for(int x=81;x<2187;x+=81)if(normal(decode(x))==x)hp.push_back(x);assert(hp.size()==13);
vector<array<int,4>> qs;
for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++)for(int l=k+1;l<13;l++){
 array<int,4>s{hp[i],hp[j],hp[k],hp[l]};bool ok=true;
 for(int a:s){if(!binary_search(s.begin(),s.end(),normal(applym(T,decode(a)))))ok=false;for(int b:s)if(a!=b)for(int c=1;c<3;c++)if(binary_search(s.begin(),s.end(),normal(add(decode(a),scale(decode(b),c)))))ok=false;}
 if(ok)qs.push_back(s);
}
cout<<"H quadrangles "<<qs.size()<<"\n";
vector<V> chart;for(int x=0;x<729;x++)chart.push_back(decode(3*x+1));
static int third[729][729];static int fixedsec[729][729];
for(int i=0;i<729;i++)for(int j=0;j<729;j++){
 third[i][j]=(enc(neg(add(chart[i],chart[j])))-1)/3;
 fixedsec[i][j]=normal(add(chart[i],neg(chart[j])));
}
int n=0,all4=0;map<array<int,4>,int> hist;
for(int id=0;id<729;id++){
 M G{};G[0]=chart[id];for(int i=1;i<7;i++)G[i]=applym(J,G[i-1]);
 // Independently enforce the generator relations and local restriction, not a scalar norm formula.
 if(prod(G,T)!=prod(T4,G))abort();
 if(prod(prod(G,G),G)!=I)continue;
 bool restr=false;for(auto R:{I,T,T2}){bool eq=true;for(int i=4;i<7;i++)if(R[i]!=G[i])eq=false;if(eq)restr=true;}if(!restr)continue;n++;
 vector<vector<int>> O;array<int,729> lab;lab.fill(-1);
 for(int x=0;x<729;x++)if(lab[x]<0){int k=O.size();vector<int> o{x};lab[x]=k;for(size_t i=0;i<o.size();i++)for(auto R:{T,G}){int y=(enc(applym(R,chart[o[i]]))-1)/3;if(lab[y]<0){lab[y]=k;o.push_back(y);}else assert(lab[y]==k);}O.push_back(o);}
 assert(O.size()==27);for(auto&o:O)assert(o.size()==27);
 uint32_t mask[27][27]{};uint16_t sec[27][27]{};
 for(int i=0;i<27;i++)for(int j=i;j<27;j++)for(int a:O[i])for(int b:O[j])if(a!=b){mask[i][j]|=1u<<lab[third[a][b]];int p=fixedsec[a][b];auto f=find(hp.begin(),hp.end(),p);if(f!=hp.end())sec[i][j]|=1u<<(f-hp.begin());}
 for(auto s:qs){uint16_t qm=0;for(int x:s)qm|=1u<<(find(hp.begin(),hp.end(),x)-hp.begin());
  int nc=0,ne=0,nt=0,nf=0;bool cand[27]{};bool edge[27][27]{};bool tri[27][27][27]{};
  for(int i=0;i<27;i++)if(!(mask[i][i]&(1u<<i))&&!(sec[i][i]&qm)){cand[i]=true;nc++;}
  for(int i=0;i<27;i++)for(int j=i+1;j<27;j++)if(cand[i]&&cand[j]&&!(sec[i][j]&qm)&&!(mask[i][i]&(1u<<j))&&!(mask[j][j]&(1u<<i))&&!(mask[i][j]&((1u<<i)|(1u<<j)))){edge[i][j]=true;ne++;}
  for(int i=0;i<27;i++)for(int j=i+1;j<27;j++)for(int k=j+1;k<27;k++)if(edge[i][j]&&edge[i][k]&&edge[j][k]&&!(mask[i][j]&(1u<<k))&&!(mask[i][k]&(1u<<j))&&!(mask[j][k]&(1u<<i))){tri[i][j][k]=true;nt++;}
  for(int i=0;i<27;i++)for(int j=i+1;j<27;j++)for(int k=j+1;k<27;k++)for(int l=k+1;l<27;l++)if(tri[i][j][k]&&tri[i][j][l]&&tri[i][k][l]&&tri[j][k][l])nf++;
  hist[{nc,ne,nt,nf}]++;all4+=nf;
 }
}
cout<<"generators "<<n<<"\n";for(auto [a,c]:hist)cout<<a[0]<<","<<a[1]<<","<<a[2]<<","<<a[3]<<" : "<<c<<"\n";cout<<"four-orbit caps "<<all4<<"\n";assert(n==81&&qs.size()==3&&all4==0);
}
