#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
const int N=2187;using B=bitset<N>;using Vec=array<int,7>;using Mat=vector<vector<int>>;
int ad[N][N],ng[N],pr[N];Vec v[N];vector<int> P;int A[6]={1,3,9,27,81,243};vector<pair<int,int>> E;vector<array<int,3>> M;int lab[6][6];
int mod(int x){return (x%3+3)%3;}
vector<int> pts(const B &b){vector<int> r;for(int x:P)if(b[x])r.push_back(x);return r;}
array<int,2> sec(int a,int b){assert(a!=b);return {pr[ad[a][b]],pr[ad[a][ng[b]]]};}
B secb(int a,int b){B r;for(int q:sec(a,b))r[q]=1;return r;}
B space(int a,int b,int c){B h;for(int x:{0,a,ng[a]})for(int y:{0,b,ng[b]})for(int z:{0,c,ng[c]})h[pr[ad[ad[x][y]][z]]]=1;h[0]=0;return h;}
bool cap(const B &b){auto s=pts(b);for(int i=0;i<(int)s.size();++i)for(int j=0;j<i;++j)if((secb(s[i],s[j])&b).any())return false;return true;}
int rankdet(Mat a,int &det){int r=0;det=1;for(int j=0;j<(int)a[0].size()&&r<(int)a.size();++j){int k=r;while(k<(int)a.size()&&!a[k][j])++k;if(k==(int)a.size())continue;if(k!=r){swap(a[k],a[r]);det=mod(-det);}int t=a[r][j];det=mod(det*t);for(int &x:a[r])x=mod(t*x);for(int i=r+1;i<(int)a.size();++i){int s=a[i][j];for(int l=0;l<(int)a[i].size();++l)a[i][l]=mod(a[i][l]-s*a[r][l]);}++r;}return r;}
int dot(const Vec &a,const Vec &b){int r=0;for(int i=0;i<7;++i)r+=a[i]*b[i];return r%3;}
struct Model{B K,F,all,own;array<B,15> H,marks;array<int,N> owner;};
bool build(const map<int,int>& L,Model &m){m=Model{};m.owner.fill(-1);for(int a:A)m.K[a]=1;for(auto [i,x]:L)m.K[x]=1;if(m.K.count()!=6+L.size()||!cap(m.K))return false;
 for(int e=0;e<15;++e){auto [i,j]=E[e];vector<int>s={A[i],A[j]};for(auto [k,x]:L)if(find(M[k].begin(),M[k].end(),e)!=M[k].end())s.push_back(x);for(int i=0;i<(int)s.size();++i)for(int j=0;j<i;++j)for(int q:sec(s[i],s[j])){if(m.owner[q]>=0&&m.owner[q]!=e)return false;m.owner[q]=e;m.own[q]=1;}if(s.size()>2){m.H[e]=space(s[0],s[1],s[2]);for(int q:s)m.marks[e][q]=1;if(m.H[e].count()!=13||(m.H[e]&m.K)!=m.marks[e])return false;m.all|=m.H[e];}}
 m.F=m.K;for(int e=0;e<15;++e)if(m.H[e].any()){for(int q:pts(m.H[e]))if(m.owner[q]>=0&&m.owner[q]!=e)return false;for(int f=0;f<e;++f){B b=m.H[e]&m.H[f];if(b.count()>1)return false;m.marks[e]|=b;m.marks[f]|=b;}}for(int e=0;e<15;++e)if(m.H[e].any()){if(m.marks[e].count()>4||!cap(m.marks[e]))return false;m.F|=m.marks[e];}return true;}
Mat gram(const B& K){Mat G(7,vector<int>(7));for(int p:pts(K))for(int i=0;i<7;++i)for(int j=0;j<7;++j)G[i][j]=mod(G[i][j]+v[p][i]*v[p][j]);return G;}
bool individual(int y,const Model& m){if(m.K[y]||m.own[y])return false;for(int x:pts(m.F))if(x!=y&&(secb(x,y)&m.F).any())return false;for(int e=0;e<15;++e)if(m.H[e][y]&&!m.marks[e][y]&&m.marks[e].count()==4)return false;
 for(int a:A){int expect=-1;for(int e=0;e<15;++e)if(m.H[e][a]&&m.H[e][y]){assert(expect<0);expect=e;}for(int q:sec(a,y)){if(m.F[q]||(m.owner[q]>=0&&m.owner[q]!=expect))return false;for(int e=0;e<15;++e)if(e!=expect&&m.H[e][q])return false;}}
 return true;}
bool pairgood(int y,int z,const Model& m){if((secb(y,z)&m.F).any())return false;for(int e=0;e<15;++e)if(m.H[e][y]&&m.H[e][z]){B t=m.marks[e];t[y]=t[z]=1;if(t.count()>4)return false;}
 for(int a=0;a<6;++a)for(int b=0;b<6;++b)if(a!=b&&(secb(A[a],y)&secb(A[b],z)).any()){int e=lab[a][b];if(!m.H[e][y]||!m.H[e][z])return false;}return true;}
// Direct physical single-slot test: no footprint packing or further T assignments required.
bool slotok(int t,int p,const B &F,const Model&m){if(F[t]||t==p||m.own[t])return false;B S=F;S[p]=S[t]=1;if(!cap(S))return false;
 for(int e=0;e<15;++e)if((S&m.H[e]).count()>4)return false;
 B an,ar,rt,at=secb(t,p);for(int u:pts(F)){an|=secb(u,p);for(int a:A)if(a!=u)ar|=secb(a,u);}for(int a:A)rt|=secb(a,t);
 if(an[t]||ar[t]||(at&(F|m.all|ar|rt|an)).any()||(rt&(F|an)).any()||rt[p])return false;
 for(int a=0;a<6;++a)for(int q:sec(A[a],t))for(int e=0;e<15;++e)if(m.H[e][q]&&(!m.H[e][t]||!m.H[e][A[a]]))return false;
 for(int u:pts(F))for(int a=0;a<6;++a)for(int b=0;b<6;++b)if(a!=b&&u!=A[b]&&(secb(A[a],t)&secb(A[b],u)).any()){int e=lab[a][b];if(!m.H[e][t]||!m.H[e][u])return false;}
 return true;}
void run(int p,const Model&m,const Mat&G){int f=0;for(int x:P){bool ok=true;for(int i=0;i<7;++i){int t=0;for(int j=0;j<7;++j)t+=G[i][j]*v[x][j];if(t%3)ok=false;}if(ok){assert(!f);f=x;}}assert(f);int drop=0;while(!v[f][drop])++drop;vector<int> keep;for(int i=0;i<7;++i)if(i!=drop)keep.push_back(i);Mat Q(6,vector<int>(6));for(int i=0;i<6;++i)for(int j=0;j<6;++j)Q[i][j]=G[keep[i]][keep[j]];int det;assert(rankdet(Q,det)==6);
 // Solve M*x=y independently by a table of all 729 inputs, not inverse elimination.
 array<array<int,6>,729> sol{};for(int i=0;i<729;++i){array<int,6>x;int t=i;for(int &z:x){z=t%3;t/=3;}int out=0,pow=1;for(int j=0;j<6;++j){int s=0;for(int k=0;k<6;++k)s+=Q[j][k]*x[k];out+=(s%3)*pow;pow*=3;}sol[out]=x;}
 auto qdot=[&](int y,int z){int k=0,pow=1;for(int i:keep){k+=v[z][i]*pow;pow*=3;}int r=0;for(int i=0;i<6;++i)r+=v[y][keep[i]]*sol[k][i];return r%3;};
 vector<int>C;for(int y:P)if(dot(v[y],v[f])==0&&individual(y,m))C.push_back(y);int n=C.size();vector<vector<int>> D(n,vector<int>(n));vector<vector<bool>> good(n,vector<bool>(n));for(int i=0;i<n;++i){D[i][i]=qdot(C[i],C[i]);for(int j=0;j<i;++j){D[i][j]=D[j][i]=qdot(C[i],C[j]);good[i][j]=good[j][i]=pairgood(C[i],C[j],m);}}
 B baseF=m.own|m.all;vector<int> anchors;for(int a:P)if(!m.F[a]&&!baseF[a]){bool ok=true;for(int x:pts(m.F))if((secb(a,x)&(m.F|baseF)).any()){ok=false;break;}if(ok)anchors.push_back(a);}
 long long cliques=0,complete=0,physical=0,anchored=0,pairs=0,excluded=0;vector<int>chosen,sgn;
 auto full=[&](){B Y;for(int i:chosen)Y[C[i]]=1;assert(Y.count()==7&&gram(Y)==G);++complete;B F=m.F|Y;if(!cap(F)||(F&m.own).any())return;for(int e=0;e<15;++e)if((F&m.H[e]).count()>4)return;++physical;B N0=baseF;for(int y:pts(Y))for(int a:A)N0|=secb(a,y);bool any=false;for(int a:anchors)if(!F[a]&&!N0[a]){bool ok=true;for(int x:pts(F))if((secb(a,x)&(F|N0)).any()){ok=false;break;}if(!ok)continue;any=true;++pairs;int empty=0;for(int e=0;e<15;++e)if((F&m.H[e]).count()==3){bool found=false;for(int t:pts(m.H[e]&~F))if(slotok(t,a,F,m)){found=true;break;}if(!found)++empty;}if(empty)++excluded;cout<<"ANCHOR "<<p;for(int y:pts(Y))cout<<" "<<y;cout<<" "<<a<<" "<<empty<<"\n";}anchored+=any;};
 function<void(int,int)> ax=[&](int start,int k){if(!k){full();return;}for(int i=start;i<n;++i)if(D[i][i]==1){bool ok=true;for(int j:chosen)if(!good[i][j]||D[i][j]){ok=false;break;}if(ok){chosen.push_back(i);ax(i+1,k-1);chosen.pop_back();}}};
 function<void(int,int,int)> supp=[&](int start,int k,int total){if(!k){++cliques;ax(0,7-total);return;}for(int i=start;i<n;++i)if(D[i][i]==mod(1-det)){for(int s:{1,2}){if(chosen.empty()&&s==2)continue;bool ok=true;for(int j=0;j<(int)chosen.size();++j)if(!good[i][chosen[j]]||mod(s*sgn[j]*D[i][chosen[j]])!=mod(-det)){ok=false;break;}if(ok){chosen.push_back(i);sgn.push_back(s);supp(i+1,k-1,total);chosen.pop_back();sgn.pop_back();}}}};
 for(int k:{4,5,7})if(k%3==det)supp(0,k,k);cout<<"R6 "<<p<<" "<<det<<" "<<n<<" "<<anchors.size()<<" "<<cliques<<" "<<complete<<" "<<physical<<" "<<anchored<<" "<<pairs<<" "<<excluded<<"\n";}
int main(){for(int i=0;i<N;++i){int x=i;for(int j=0;j<7;++j){v[i][j]=x%3;x/=3;}}for(int a=0;a<N;++a)for(int b=0;b<N;++b){int x=0,p=1;for(int j=0;j<7;++j){x+=p*((v[a][j]+v[b][j])%3);p*=3;}ad[a][b]=x;if(!x)ng[a]=b;}for(int i=1;i<N;++i){pr[i]=min(i,ng[i]);if(pr[i]==i)P.push_back(i);}for(int a=0;a<6;++a)for(int b=a+1;b<6;++b){lab[a][b]=lab[b][a]=E.size();E.emplace_back(a,b);}for(int i=0;i<15;++i)for(int j=i+1;j<15;++j)for(int k=j+1;k<15;++k){set<int>s;for(int e:{i,j,k}){s.insert(E[e].first);s.insert(E[e].second);}if(s.size()==6)M.push_back({i,j,k});}assert(M.size()==15);
 map<int,int>L={{0,729},{1,733},{9,1003},{12,1009},{5,1063},{3,1053}};Model base;assert(build(L,base));int count[8]={};for(int p:P){if(base.F[p]||base.own[p]||base.all[p])continue;bool ok=true;for(int x:pts(base.F))if((secb(x,p)&base.F).any()){ok=false;break;}if(!ok)continue;L[7]=p;Model m;if(build(L,m)){Mat G=gram(m.K);int det,r=rankdet(G,det);++count[r];if(r==7)assert(det==2);if(r==6)run(p,m,G);}L.erase(7);}cout<<"RANKS "<<count[5]<<" "<<count[6]<<" "<<count[7]<<"\n";}
