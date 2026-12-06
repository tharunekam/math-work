#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Record=array<unsigned,8>;
// F9 is F3[i], i^2=-1, encoded by 3*real+imaginary.
int fa(int a,int b){return 3*((a/3+b/3)%3)+(a%3+b%3)%3;}
int fm(int a,int b){return 3*((a/3*(b/3)-(a%3)*(b%3)+9)%3)+(a/3*(b%3)+(a%3)*(b/3))%3;}
int fs(int a,int s){return 3*((a/3*s)%3)+(a%3*s)%3;}
int fc(int a){return fm(fm(a,a),fm(a,a));} // 0, 1, or -1 (encoded 0,3,6)
int fi(int a){for(int b=1;b<9;b++)if(fm(a,b)==3)return b;abort();}
const int T[4]={3,1,4,5};
// Vector coordinate order (h_re,h_im,r,u_re,u_im,t_re,t_im), little endian.
int packed(int f){return f/3+3*(f%3);}
uint16_t addtable[2187][2187],negative[2187],canon[2187];
int vadd(int a,int b){return addtable[a][b];}
int minusv(int a,int b){return vadd(a,negative[b]);}
int point(int h,int r,int u,int t){return canon[packed(h)+9*r+27*packed(u)+243*packed(t)];}
vector<int> H; vector<int> orbits[108];
void init(){
 for(int a=0;a<2187;a++){int n=0,x=a,p=1;for(int k=0;k<7;k++,p*=3,x/=3)n+=p*((3-x%3)%3);negative[a]=n;canon[a]=min(a,n);}
 for(int a=0;a<2187;a++)for(int b=0;b<2187;b++){int x=a,y=b,p=1,s=0;for(int k=0;k<7;k++,p*=3,x/=3,y/=3)s+=p*((x%3+y%3)%3);addtable[a][b]=s;}
 for(int p=1;p<27;p++)if(canon[p]==p)H.push_back(p);
 for(int j=0;j<4;j++)for(int d=0;d<3;d++)for(int c=0;c<9;c++)for(int u=0;u<9;u++)orbits[27*j+9*d+c].push_back(point(fa(c,fs(fm(fm(u,u),fi(T[j])),2)),d,u,T[j]));
}
bool hcap(const array<int,4>&q){for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=0;k<4;k++)if(k!=i&&k!=j&&(H[q[k]]==canon[vadd(H[q[i]],H[q[j]])]||H[q[k]]==canon[minusv(H[q[i]],H[q[j]])]))return false;return true;}
// Same-chart constraints from the quadratic identity, not from point triples.
bool local(const array<int,4>&Q,int t,const vector<int>&S){
 for(int i=0;i<(int)S.size();i++)for(int j=i+1;j<(int)S.size();j++){
  int a=S[i],b=S[j],c=fa(a%9,fs(b%9,2)),d=(a/9+3-b/9)%3;
  if(d==0&&fc(c)==fc(T[t]))return false;
  int hp=point(c,d,0,0);for(int q:Q)if(hp==H[q])return false;
  for(int k=j+1;k<(int)S.size();k++)if((a/9+b/9+S[k]/9)%3==0){int z=fa(fa(a%9,b%9),S[k]%9);if(z==0||fc(z)==fc(T[t]))return false;}
 }
 return true;
}
vector<Mask> localsets(const array<int,4>&Q,int t,int n,bool anchor){
 vector<Mask>out;vector<int>s;auto rec=[&](auto&&self,int a){if((int)s.size()==n){if(local(Q,t,s)){Mask m=0;for(int x:s)m|=1u<<x;out.push_back(m);}return;}for(int x=a;x<=27-(n-(int)s.size());x++){s.push_back(x);self(self,x+1);s.pop_back();}};
 if(anchor){s.push_back(0);rec(rec,1);}else rec(rec,0);return out;
}
Mask clash[4][4][4][27][27];
void crossinit(){for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++){
 int e=0,f=0;for(int a:{1,2})for(int b:{1,2})if(fa(fa(T[i],fs(T[j],a)),fs(T[k],b))==0){e=a;f=b;}assert(e&&f);
 int A=T[i],B=fs(T[j],e),character=fc(fm(fm(A,B),fa(A,B)));
 for(int x=0;x<27;x++)for(int y=0;y<27;y++)for(int z=0;z<27;z++)if((x/9+e*(y/9)+f*(z/9))%3==0){int c=fa(fa(x%9,fs(y%9,e)),fs(z%9,f));if(c==0||fc(c)==character){clash[i][j][k][x][y]|=1u<<z;clash[i][k][j][x][z]|=1u<<y;clash[j][k][i][y][z]|=1u<<x;}}
 }}
vector<int> labels(Mask m){vector<int>v;for(int j=0;j<27;j++)if(m&(1u<<j))v.push_back(j);return v;}
Mask ban(int i,int j,int k,Mask a,Mask b){Mask m=0;for(int x:labels(a))for(int y:labels(b))m|=clash[i][j][k][x][y];return m;}
int la(int a,int b){return fa(a%9,b%9)+9*((a/9+b/9)%3);}
int ls(int a,int s){return fs(a%9,s)+9*((a/9*s)%3);}
Mask translated(Mask m,int offset){Mask n=0;for(int x:labels(m))n|=1u<<la(x,offset);return n;}
array<Mask,4> normalize(const array<Mask,4>&m){auto best=m;for(int a:labels(m[0]))for(int b:labels(m[1])){int x=ls(a,2),y=ls(b,2);array<Mask,4> n={translated(m[0],x),translated(m[1],y),translated(m[2],la(x,y)),translated(m[3],la(x,ls(y,2)))};best=min(best,n);}return best;}
set<Record> capcensus(){set<Record>caps;long long total=0;int qcount=0;crossinit();for(int a=0;a<13;a++)for(int b=a+1;b<13;b++)for(int c=b+1;c<13;c++)for(int d=c+1;d<13;d++){
 array<int,4> Q={a,b,c,d};if(!hcap(Q))continue;bool j=false,good=true;for(int q:Q)if(H[q]<9){j=true;if(H[q]!=1&&H[q]!=3)good=false;}if(!j||!good)continue;qcount++;
 auto A=localsets(Q,0,4,true),B=localsets(Q,1,4,true),C=localsets(Q,2,2,false),D=localsets(Q,3,2,false);
 for(Mask x:A)for(Mask y:B){Mask cban=ban(0,1,2,x,y),dban=ban(0,1,3,x,y);for(Mask z:C)if(!(z&cban)){Mask f=dban|ban(0,2,3,x,z)|ban(1,2,3,y,z);for(Mask w:D)if(!(w&f)){total++;auto v=normalize({x,y,z,w});Record r;for(int k=0;k<4;k++){r[k]=Q[k];r[4+k]=v[k];}caps.insert(r);}}}
 }
 cout<<"independent cap census: Q="<<qcount<<" anchored="<<total<<" canonical="<<caps.size()<<endl;assert(qcount==54&&total==186624&&caps.size()==11664);return caps;
}
// Point-centred search: reconstruct every possible host span(p,a,b)
// through p using two short directions. Only compatibility with H is tested.
long long pairs=0,spans=0,four=0,nhbad=0,nonsbad=0;
bool hashost(const vector<int>&S,int p){
 bool shortp[2187]={};for(int x:S)shortp[x]=true;assert(!shortp[p]);
 for(int i=0;i<(int)S.size();i++)for(int j=i+1;j<(int)S.size();j++){
  pairs++;int a=S[i],b=S[j],c=canon[vadd(a,b)],d=canon[minusv(a,b)];if(p==a||p==b||p==c||p==d)continue;spans++;
  int q[13]={p},k=1,shorts=0;for(int v:{a,b,c,d}){q[k++]=v;q[k++]=canon[vadd(v,p)];q[k++]=canon[minusv(v,p)];}assert(k==13);
  for(int x:q)shorts+=shortp[x];if(shorts!=4)continue;four++;
  int nh=0;bool good=true;for(int x:q)if(x<27){nh++;if(!shortp[x])good=false;}if(nh>1){nhbad++;continue;}if(!good){nonsbad++;continue;}
  return true;
 }
 return false;
}
int main(){init();auto caps=capcensus();int checked=0;map<int,int> holehist;ofstream cert("H-only-holes.txt");
for(const auto&r:caps){vector<int>S;for(int k=0;k<4;k++)S.push_back(H[r[k]]);for(int t=0;t<4;t++)for(int j:labels(r[4+t]))for(int p:orbits[27*t+j])S.push_back(p);sort(S.begin(),S.end());assert(S.size()==112&&adjacent_find(S.begin(),S.end())==S.end());int holes=0;for(int j=0;j<27;j++){if(r[4+j/27]&(1u<<(j%27)))continue;if(!hashost(S,orbits[j][0])){holes++;if(holes==1){for(auto v:r)cert<<v<<" ";cert<<j<<"\n";}}}assert(holes==2);holehist[holes]++;checked++;if(checked%1000==0)cerr<<checked<<endl;}
assert(checked==11664);cout<<"H-only replay: caps="<<checked<<" pairs="<<pairs<<" spans="<<spans<<" four-short spans="<<four<<" H dimension conflicts="<<nhbad<<" H nonshort conflicts="<<nonsbad<<endl;for(auto [k,v]:holehist)cout<<"HOLES "<<k<<" "<<v<<endl;
}
