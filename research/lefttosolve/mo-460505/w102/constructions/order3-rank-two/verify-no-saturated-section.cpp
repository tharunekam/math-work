#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187, P=1093, CMAX=216;
using V=array<int,7>; using B=bitset<CMAX>; using H=bitset<P>;
int mod(int x){return (x%3+3)%3;}
int enc(V v){int n=0;for(int x:v)n=3*n+mod(x);return n;}
V vv[N];int neg[N],cn[N],idx[N],pt[P];
uint16_t plusp[P][P],minusp[P][P]; H orth[P];
int add(int x,int y,int s){V z{};for(int i=0;i<7;i++)z[i]=vv[x][i]+s*vv[y][i];return cn[enc(z)];}
int g(int x){auto v=vv[x];v[0]+=v[3];v[1]+=v[4];v[3]+=v[5];v[4]+=v[6];return cn[enc(v)];}
void init(){int n=0;for(int x=0;x<N;x++){int t=x;for(int i=6;i>=0;i--){vv[x][i]=t%3;t/=3;}auto v=vv[x];for(int&i:v)i=-i;neg[x]=enc(v);cn[x]=min(x,neg[x]);if(x&&cn[x]==x){idx[x]=n;pt[n++]=x;}}assert(n==P);for(int x=0;x<N;x++)idx[x]=x?idx[cn[x]]:-1;
 for(int i=0;i<P;i++)for(int j=0;j<P;j++){if(i!=j){plusp[i][j]=idx[add(pt[i],pt[j],1)];minusp[i][j]=idx[add(pt[i],pt[j],-1)];}int d=0;for(int k=0;k<7;k++)d+=vv[pt[i]][k]*vv[pt[j]][k];if(d%3==0)orth[i].set(j);}}
int T[4][2]={{0,1},{1,0},{1,1},{1,2}};
struct O{array<int,3> p;int chart,layer;};
O orbit(int c,int z,int k){int v=k/9,a=k%9;int t0=T[c][0],t1=T[c][1],b0=mod(-t1),b1=t0;O o{{},c,z};for(int u=0;u<3;u++){int q=u*(u-1)/2;V x{a/3+q*t0+u*v*b0,a%3+q*t1+u*v*b1,z,u*t0+v*b0,u*t1+v*b1,t0,t1};o.p[u]=idx[cn[enc(x)]];}assert(o.p[0]!=o.p[1]&&o.p[1]!=o.p[2]&&o.p[0]!=o.p[2]);assert(idx[g(pt[o.p[0]])]==o.p[1]&&idx[g(pt[o.p[1]])]==o.p[2]&&idx[g(pt[o.p[2]])]==o.p[0]);return o;}
int Qs[6][4]={{1,3,9,13},{1,3,10,14},{1,4,10,13},{1,4,10,13},{1,4,10,13},{1,4,10,13}};
uint32_t Ms[6][4]={{3154449,2753569,67117312,16781440},{3154449,2753569,67117312,16781440},{3154449,2753569,67117312,16781440},{2433033,16778368,2687752,67109889},{2756641,33562632,2368530,264320},{4210720,8389136,950275,2392594}};
vector<int> base, chosen;vector<O>C;B adj[CMAX],forb[CMAX][CMAX],groups[20];int caps[20],ng,owner[P]; B bad[2]; bool active[2]; int badChosen[2]; uint64_t cutNodes=0;vector<int> memberships[CMAX];
array<uint8_t,P> bsec,osec[CMAX];
uint64_t nodes=0,leaves=0,complete=0,noncomplete=0,excluded=0,unresolved=0,limit=0;bool halted=false;int rootStart=0,rootEnd=CMAX,rootSlots=0;ofstream out;
bool cap(vector<int> p){H s;for(int x:p){if(s[x])return false;s.set(x);}for(int i=0;i<(int)p.size();i++)for(int j=0;j<i;j++)if(s[plusp[p[i]][p[j]]]||s[minusp[p[i]][p[j]]])return false;return true;}
void setup(int z){for(int q:Qs[z])base.push_back(idx[q*81]);for(int i=0;i<4;i++)for(int k=0;k<27;k++)if(Ms[z][i]&(1u<<k)){auto o=orbit(i,0,k);base.insert(base.end(),o.p.begin(),o.p.end());}assert(base.size()==58&&cap(base));
 for(int i=0;i<4;i++)for(int h=1;h<=2;h++)for(int k=0;k<27;k++){auto o=orbit(i,h,k);auto p=base;p.insert(p.end(),o.p.begin(),o.p.end());if(cap(p))C.push_back(o);}assert(C.size()<=CMAX);fill(owner,owner+P,-1);for(int i=0;i<(int)C.size();i++)for(int p:C[i].p){assert(owner[p]<0);owner[p]=i;}
 for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++){auto p=base;p.insert(p.end(),C[i].p.begin(),C[i].p.end());p.insert(p.end(),C[j].p.begin(),C[j].p.end());if(!cap(p))continue;adj[i].set(j);adj[j].set(i);for(int x:C[i].p)for(int y:C[j].p)for(int k:{plusp[x][y],minusp[x][y]})if(owner[k]>=0)forb[i][j].set(owner[k]);forb[j][i]=forb[i][j];}
 auto group=[&](int c,auto predicate){caps[ng]=c;for(int i=0;i<(int)C.size();i++)if(predicate(C[i])){groups[ng].set(i);memberships[i].push_back(ng);}ng++;};
 for(int i=0;i<4;i++)group(12-__builtin_popcount(Ms[z][i]),[&](O o){return o.chart==i;});for(int i=0;i<4;i++)for(int h=1;h<=2;h++)group(6,[&](O o){return o.chart==i&&o.layer==h;});
 assert(ng==12);for(int p:base)for(int i=0;i<P;i++)bsec[i]+=orth[p][i];for(int k=0;k<(int)C.size();k++)for(int p:C[k].p)for(int i=0;i<P;i++)osec[k][i]+=orth[p][i];
 // The 168-hyperplane certificate and its image under an involution fixing the base.
 int ns0[]={4,5,250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402};
 int ns1[]={4,5,250,274,297,814,823,829,1056,1058,1069,1070,1074,1076,1298,1304,1309,1312,1318,1321};
 int ns5[]={1,3,326,327,351,359,382,386,811,813,820,822,828,835,1142,1144,1160,1221,1229,1238};
 int* ns=z==1?ns1:z==5?ns5:ns0;
 int cf[N]={};for(int p:pt){int x=p;for(int r=0;r<3;r++){for(int j=0;j<20;j++){int d=0;for(int k=0;k<7;k++)d+=vv[ns[j]][k]*vv[x][k];if(d%3==0)cf[p]+=(j<2?1:3);}x=g(x);}}
 auto f=[&](int p){auto v=vv[p];v[0]+=2*v[2];v[1]+=2*v[2];v[2]*=2;return cn[enc(v)];};
 for(int t=0;t<2;t++){auto coeff=[&](int p){return cf[t?f(p):p];};active[t]=(z==0||(t==0&&(z==1||z==5)))&&all_of(base.begin(),base.end(),[&](int p){return coeff(pt[p])<=33;});if(active[t])for(int i=0;i<(int)C.size();i++)for(int p:C[i].p)if(coeff(pt[p])>33)bad[t].set(i);}
 // F need not fix the base for validity; the inequality is valid for every cap supported on its good set.
 assert(168*24>108*33);
 cerr<<"candidates "<<C.size()<<" cuts "<<active[0]<<","<<active[1]<<" good "<<C.size()-bad[0].count()<<","<<C.size()-bad[1].count()<<"\n";
}
void leaf(){leaves++;vector<int> p=base;for(int i:chosen)p.insert(p.end(),C[i].p.begin(),C[i].p.end());assert(p.size()==112&&cap(p));H cover;for(int i:p)cover.set(i);for(int i=0;i<112;i++)for(int j=0;j<i;j++){cover.set(plusp[p[i]][p[j]]);cover.set(minusp[p[i]][p[j]]);}if(cover.count()!=P){noncomplete++;return;}complete++;
 array<uint8_t,P> s=bsec;for(int i:chosen)for(int j=0;j<P;j++)s[j]+=osec[i][j];
 // Exact equal-multiplicity low-section certificate, no solver or rounding.
 H low;int mn=*min_element(s.begin(),s.end());for(int t=mn;t<=36;t++){for(int j=0;j<P;j++)if(s[j]==t)low.set(j);int m=low.count(),mx=0;for(int i:p)mx=max(mx,(int)(orth[i]&low).count());if(24*m>108*mx){excluded++;return;}}
 unresolved++;if(out){out<<"[";for(int i=0;i<112;i++)out<<(i?",":"")<<pt[p[i]];out<<"]\n";}
}
void dfs(B p,int depth){if(halted)return;if(limit&&++nodes>limit){halted=true;return;}if(!limit)nodes++;for(int t=0;t<2;t++)if(active[t]&&!badChosen[t]&&!(p&bad[t]).any()){cutNodes++;return;} if(depth==18){for(int t=0;t<2;t++)if(active[t]&&!badChosen[t]){cutNodes++;return;}leaf();return;}if((int)p.count()<18-depth)return;
 vector<int>a,cl;B r=p;int n=0;while(r.any()){n++;B q=r;while(q.any()){int v=q._Find_first();a.push_back(v);cl.push_back(n);r.reset(v);q.reset(v);q&=~adj[v];}}
 int slot=0;for(int k=(int)a.size()-1;k>=0;k--){if(halted||depth+cl[k]<18)return;int v=a[k];if(depth==0){int thisslot=slot++;rootSlots=max(rootSlots,slot);if(thisslot<rootStart||thisslot>=rootEnd){p.reset(v);continue;}cerr<<"root "<<thisslot<<" vertex "<<v<<" nodes "<<nodes<<" leaves "<<leaves<<"\n";}
 B next=p&adj[v];for(int u:chosen)next&=~forb[v][u];for(int t:memberships[v])if(--caps[t]==0)next&=~groups[t];chosen.push_back(v);for(int t=0;t<2;t++)badChosen[t]+=bad[t][v];dfs(next,depth+1);for(int t=0;t<2;t++)badChosen[t]-=bad[t][v];chosen.pop_back();for(int t:memberships[v])caps[t]++;p.reset(v);}
}
int main(int argc,char**argv){int z=argc>1?stoi(argv[1]):0;limit=argc>2?stoull(argv[2]):0;rootStart=argc>3?stoi(argv[3]):0;rootEnd=argc>4?stoi(argv[4]):CMAX;if(argc>5)out.open(argv[5]);init();setup(z);B p;for(int i=0;i<(int)C.size();i++)p.set(i);dfs(p,0);cout<<"{\"class\":"<<z<<",\"candidates\":"<<C.size()<<",\"nodes\":"<<nodes<<",\"leaves\":"<<leaves<<",\"complete\":"<<complete<<",\"noncomplete\":"<<noncomplete<<",\"excluded\":"<<excluded<<",\"unresolved\":"<<unresolved<<",\"root_slots\":"<<rootSlots<<",\"cut_nodes\":"<<cutNodes<<",\"halted\":"<<(halted?"true":"false")<<"}\n";}
