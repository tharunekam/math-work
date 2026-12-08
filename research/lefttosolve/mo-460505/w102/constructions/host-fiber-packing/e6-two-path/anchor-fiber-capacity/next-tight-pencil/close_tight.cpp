#include <bits/stdc++.h>
using namespace std;
const int N=2187; using B=bitset<N>; int ad[N][N],ng[N],ca[N],d[N][7],pw[]={1,3,9,27,81,243,729};vector<int>P,A={1,3,9,27,81};
int add(int x,int y){return ad[x][y];} int sub(int x,int y){return ad[x][ng[y]];}
B sec(int x,int y){B b;b.set(ca[add(x,y)]);b.set(ca[sub(x,y)]);return b;}
B pspan(vector<int> xs){set<int>s={0};for(int x:xs){auto t=s;for(int y:t){s.insert(add(y,x));s.insert(sub(y,x));}}B b;for(int x:s)if(x)b.set(ca[x]);return b;}
vector<int> vals(B b){vector<int>v;for(int x=b._Find_first();x<N;x=b._Find_next(x))v.push_back(x);return v;}
B bits(vector<int>v){B b;for(int x:v)b.set(x);return b;}
B ends(int x){B b;for(int a:A)if(a!=x)b|=sec(a,x);return b;}
B pairends(vector<int> v){B b;for(int i=0;i<v.size();i++)for(int j=0;j<i;j++)b|=sec(v[i],v[j]);return b;}
struct H {B h,s,t,et,n;};
bool compat(H x,H y){B i=x.h&y.h;return i.count()<=1 && (i&~(x.s&y.s)).none();}
int main(){for(int x=0;x<N;x++){int t=x;for(int i=0;i<7;i++){d[x][i]=t%3;t/=3;ng[x]+=(3-d[x][i])%3*pw[i];}ca[x]=x;for(int i=0;i<7;i++)if(d[x][i]){if(d[x][i]==2)ca[x]=ng[x];break;}if(x&&ca[x]==x)P.push_back(x);}for(int x=0;x<N;x++)for(int y=0;y<N;y++)for(int i=0;i<7;i++)ad[x][y]+=(d[x][i]+d[y][i])%3*pw[i];
 set<pair<int,int>> cases={{0,601},{0,637},{1,601},{1,637},{2,588},{2,628},{2,670},{3,588},{3,628},{3,670}};
 B HH;for(int x:P)if(d[x][6]==0)HH.set(x);
 int row=0;while(true){vector<int>L(8),K(20),Y(4);if(!(cin>>L[0]))break;for(int i=1;i<8;i++)cin>>L[i];for(int &x:Y)cin>>x;for(int &x:K)cin>>x;B kb=bits(K),F,ks=pairends(K),aa=bits(A),lb=bits(L),yb=bits(Y),tk=kb&~(aa|lb|yb);vector<H>fixed;for(int i=0;i<10;i++){vector<int>v(4);for(int &x:v)cin>>x;H h{pspan(v),bits(v),{}, {}, {}};h.n=h.h&~h.s;assert(h.h.count()==13);F|=h.n;fixed.push_back(h);}for(int x:K)F|=ends(x);
 B base=~(kb|F|ks);for(int p:P)if(cases.count({row,p})){assert(base[p]&&HH[p]);B pe;for(int x:K){B e=sec(p,x);assert((e&(kb|F|pe)).none());pe|=e;}assert(pe.count()==40);B pp=bits({p});vector<int>T;map<int,B>E,EP;for(int t:P)if(HH[t]&&base[t]&&t!=p&&!pe[t]){B e=ends(t),pt=sec(p,t);if(e.count()==10&&(e&(kb|F|pe|pp)).none()&&(pt&(kb|F|e)).none()){T.push_back(t);E[t]=e;EP[t]=pt;}}
 assert(T.size()==11||T.size()==14);int n=T.size();int q[N];for(int x:P)q[x]=min({x,ca[add(p,x)],ca[sub(x,p)]}); // min of three fibre lifts (projective normalisation)
 auto proj=[&](B X){B out;for(int x:vals(X&HH)){assert(x!=p);out.set(q[x]);}return out;};B fproj=proj(F);assert(fproj.count()==71||fproj.count()==72);
 B inside=kb&HH;int W=12+4*(aa&HH).count()+(lb&HH).count()+2*(yb&HH).count()+3*(tk&HH).count();assert((W-24)%3==0);int fixedn=0;array<B,5> neigh;for(auto &h:fixed){fixedn+=(h.h&~HH).none();for(int i=0;i<5;i++)if(h.s[A[i]])neigh[i]|=h.s;}
 for(int i=0;i<5;i++){neigh[i].reset(A[i]);assert(neigh[i].count()==12);}
 vector<int>opts=vals(inside|bits(T));struct R{B h,s,fp;unsigned need,bad;};vector<R> cand;
 for(int i=0;i<opts.size();i++)for(int j=i+1;j<opts.size();j++)for(int k=j+1;k<opts.size();k++)for(int l=k+1;l<opts.size();l++){
 vector<int>vv={opts[i],opts[j],opts[k],opts[l]};B s=bits(vv);int ac=(s&aa).count();if(ac>1||(!ac&&(s&lb).any())||(pairends(vv)&s).any())continue;B h=pspan(vv);if(h.count()!=13||(h&~HH).any()||(h&kb)!=(s&kb)||h[p]||(h&pe).any())continue;bool ok=true;for(auto &f:fixed){B is=h&f.h;if(is.count()>1||(is&~(s&f.s)).any())ok=false;}if(!ok)continue;
 for(int a:A)for(int x:vals(kb|s))if(a!=x&&(sec(a,x)&h).any()&&!(s[a]&&s[x]))ok=false;if(!ok)continue;B fp=proj(h&~s);if((fp|fproj).count()>84)continue;unsigned need=0,bad=0;for(int t=0;t<n;t++){int x=T[t];if(s[x])need|=1u<<t;if((h[x]&&!s[x])||(EP[x]&h).any())bad|=1u<<t;for(int a:A)if((sec(a,x)&h).any()&&!(s[a]&&s[x]))bad|=1u<<t;}if(need&bad)continue;cand.push_back({h,s,fp,need,bad});}
 int capbad=0,fibbad=0,elig=0,hostbad=0,maxgood=0,maxn=0;vector<unsigned> survivors;for(unsigned m=0;m<(1u<<n);m++){
 B ts;for(int i=0;i<n;i++)if(m>>i&1)ts.set(T[i]);auto vv=vals(ts);B kkp=kb|pp|ts;bool ok=(pairends(vals(kkp))&kkp).none();B used=F|pe,ps=F|pe;for(int t:vv){if((E[t]&(used|ts|pp)).any()||(EP[t]&(used|E[t]|ts|pp)).any()){ok=false;break;}used|=E[t]|EP[t];ps|=E[t];}
 if(!ok){capbad++;continue;}B f=proj(F);for(int t:vv)f|=proj(E[t]);if(f.count()>84){fibbad++;continue;}elig++;
 int c=(W-24)/3+vv.size(),amax=(84-f.count())/3;int req=max(0,c-amax-fixedn);array<int,5> low{},num{};int sum=0;for(int i=0;i<5;i++){int cnt=((inside|ts)&~(neigh[i]|bits({A[i]}))).count();low[i]=max(0,(cnt-7)/2);sum+=low[i];}req=max(req,sum);int good=0;for(auto &r:cand)if(!(r.need&~m)&&!(r.bad&m)&&(r.fp|f).count()<=84){good++;for(int i=0;i<5;i++)num[i]+=r.s[A[i]];}maxgood=max(maxgood,good);bool no=good<req;for(int i=0;i<5;i++)no|=num[i]<low[i];if(no){hostbad++;continue;}survivors.push_back(m);maxn=max(maxn,int(vv.size()));}
 cout<<row<<" "<<p<<" "<<n<<" "<<cand.size()<<" "<<capbad<<" "<<fibbad<<" "<<elig<<" "<<hostbad<<" "<<maxgood<<" "<<maxn<<" "<<survivors.size();for(auto m:survivors)cout<<" "<<m;cout<<"\n";
 }row++;}
}
