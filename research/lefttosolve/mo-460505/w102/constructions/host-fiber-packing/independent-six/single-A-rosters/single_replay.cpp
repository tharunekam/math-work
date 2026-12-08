#include <cstdint>
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187;using B=bitset<N>;using E=pair<int,int>;using M=array<E,3>;using Pt=vector<int>;
uint16_t plusv[N][N];int negv[N],norm[N];vector<int> projective;const array<int,6>A={1,3,9,27,81,243};vector<M> matches;vector<E> labels;B AB;
void matching(vector<int> v,vector<E> e){if(v.empty()){M m;copy(e.begin(),e.end(),m.begin());matches.push_back(m);return;}int a=v[0];for(int i=1;i<(int)v.size();i++){auto w=v;int b=w[i];w.erase(w.begin()+i);w.erase(w.begin());auto t=e;t.push_back({a,b});matching(w,t);}}
void init(){for(int x=0;x<N;x++){int v=x,n=0,p=1;for(int j=0;j<7;j++,p*=3,v/=3)n+=(3-v%3)%3*p;negv[x]=n;norm[x]=min(x,n);if(x&&x==norm[x])projective.push_back(x);for(int y=0;y<N;y++){int a=x,b=y,s=0,p=1;for(int j=0;j<7;j++,p*=3,a/=3,b/=3)s+=(a%3+b%3)%3*p;plusv[x][y]=s;}}for(int a:A)AB[a]=1;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)labels.push_back({i,j});matching({0,1,2,3,4,5},{});}
array<int,2> sec(int x,int y){return {norm[plusv[x][y]],norm[plusv[x][negv[y]]]};}B sb(int x,int y){B b;for(int z:sec(x,y))b[z]=1;return b;}
B plane(int x,int y,int z){B b;for(int a:{0,x,negv[x]})for(int c:{0,y,negv[y]})for(int d:{0,z,negv[z]})b[norm[plusv[plusv[a][c]][d]]]=1;b[0]=0;return b;}
Pt points(const B&b){Pt t;for(int x:projective)if(b[x])t.push_back(x);return t;}
bool cap(const B&b){auto t=points(b);for(int i=0;i<(int)t.size();i++)for(int j=0;j<i;j++)if((sb(t[i],t[j])&b).any())return false;return true;}
struct Host{E e;B h;};
struct Ans{string status;int domain,a,x;};
Ans test(array<int,7>s,array<int,7>L,array<int,7>Y,int p){B F=AB;for(int x:L)F[x]=1;for(int x:Y)F[x]=1;vector<Host> H;B U;map<E,int> hi;for(E e:labels){int x=-1;for(int i=0;i<7;i++)if(find(matches[s[i]].begin(),matches[s[i]].end(),e)!=matches[s[i]].end()){x=L[i];break;}if(x<0)continue;B h=plane(A[e.first],A[e.second],x);hi[e]=H.size();H.push_back({e,h});U|=h;}
 for(int i=0;i<(int)H.size();i++)for(int j=0;j<i;j++)F|=H[i].h&H[j].h;
 B Kp=F;Kp[p]=1;if(!cap(Kp))return {"base",0,0,0};for(auto &h:H)if((h.h&F).count()>4)return {"base",0,0,0};
 vector<pair<int,int>> O[N];B R,P0;Pt f=points(F),kp=points(Kp);for(int x:f){P0|=sb(p,x);for(int a:A)if(x!=a)for(int q:sec(a,x)){O[q].push_back({a,x});R[q]=1;}}if((R&F).any()||(P0&(U|R|F)).any())return {"base",0,0,0};
 B C;for(int t:projective){if((Kp|R|P0)[t])continue;bool ok=true;for(int x:kp)if((sb(t,x)&Kp).any()){ok=false;break;}if(!ok)continue;for(auto &h:H)if(h.h[t]&&(F&h.h).count()==4){ok=false;break;}if(!ok)continue;B at=sb(p,t);if((at&(U|R|F)).any())continue;
 for(int ai=0;ai<6&&ok;ai++){int a=A[ai];for(int q:sec(a,t)){if((F|P0|at)[q]||q==p){ok=false;break;}for(auto&h:H)if(h.h[q]&&!(h.h[a]&&h.h[t])){ok=false;break;}if(!ok)break;for(auto [b,x]:O[q]){if(b==a){ok=false;break;}int bi=find(A.begin(),A.end(),b)-A.begin();E e=minmax(ai,bi);if(hi.count(e)&&!(H[hi[e]].h[t]&&H[hi[e]].h[x])){ok=false;break;}}if(!ok)break;}}
 if(ok)C[t]=1;}
 B S=F|C;Pt sp=points(S);
 auto valid=[&](B h,int a){if(h.count()!=13||(h&AB).count()!=1||!h[a]||h[p]||(h&P0).any())return false;B req=h&F;for(auto &g:H){B it=h&g.h;if(it.count()>1)return false;req|=it;}for(int q:points(h))for(auto [b,x]:O[q]){req[b]=1;req[x]=1;}if((req&~(h&S)).any()||req.count()>4)return false;
 // Enumerate every four-element subset of h intersect S containing the requirements, rather than complement combinations.
 Pt z=points(h&S);for(int i=0;i<(int)z.size();i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++){B r;r[z[i]]=r[z[j]]=r[z[k]]=r[z[l]]=1;if((req&~r).any()||!cap(r))continue;bool ok=true;for(int t:points(r&C)){if((sb(p,t)&h).any()){ok=false;break;}for(int b:A)if(b!=a&&(sb(b,t)&h).any()){ok=false;break;}if(!ok)break;}if(ok)return true;}return false;};
 for(int ai=0;ai<6;ai++){int a=A[ai];bool fixed=true;for(E e:labels)if((e.first==ai||e.second==ai)&&!hi.count(e)){fixed=false;break;}if(!fixed)continue;for(int x:f){if(AB[x])continue;bool covered=false;for(auto&h:H)if(h.h[a]&&h.h[x]){covered=true;break;}if(covered)continue;bool found=false;for(int z:sp){if(z==a||z==x)continue;if(valid(plane(a,x,z),a)){found=true;break;}}if(!found)return {"empty",(int)C.count(),a,x};}}
 return {"pass",(int)C.count(),0,0};}
int main(){init();ifstream in("connected-input.txt");int ri,p;map<string,int>cnt;while(in>>ri){array<int,7>s,L,Y;for(int&x:s)in>>x;for(int&x:L)in>>x;for(int&x:Y)in>>x;in>>p;auto r=test(s,L,Y,p);cnt[r.status]++;cout<<ri;for(int x:Y)cout<<' '<<x;cout<<' '<<p<<' '<<r.status<<' '<<r.domain<<' '<<r.a<<' '<<r.x<<endl;}for(auto [s,n]:cnt)cerr<<s<<' '<<n<<endl;}
