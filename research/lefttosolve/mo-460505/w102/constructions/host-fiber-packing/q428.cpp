#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int N=729;
using B=bitset<N>; using P=pair<int,int>;
int a[N][N],neg[N],pr[N];
int sum(int x,int y){int z=0;for(int k=1;k<N;k*=3,x/=3,y/=3)z+=k*((x+y)%3);return z;}
int sub(int x,int y){return a[x][neg[y]];}
B span(int x,int y){B b;for(int i:{0,x,neg[x]})for(int j:{0,y,neg[y]})b.set(a[i][j]);return b;}
B translate(B b,int x){B c;for(int i=0;i<N;i++)if(b[i])c.set(a[i][x]);return c;}
B project(B b){B c;for(int i=1;i<N;i++)if(b[i])c.set(pr[i]);return c;}
P pairkey(int x,int y){return minmax(x,y);}
B bits(vector<int> v){B b;for(int x:v)b.set(x);return b;}
struct Host{B I,O,W,L,good;int label;}; // >=0 pair; -1 triple; -2 anchor
int main(){
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){a[i][j]=sum(i,j);if(!a[i][j])neg[i]=j;}for(int i=0;i<N;i++)pr[i]=min(i,neg[i]);
 vector<int> S={1,3,9,27,81,94,112,134,253,263,362,374,449,423,159,473,430,274,330};
 const vector<array<int,4>> six={{2,3,94,112},{0,2,253,263},{1,2,362,374},{0,3,134,159},{1,3,449,473},{0,1,423,430}};
 // Direct linear map from the two authoritative remote representatives.
 const vector<int> basis={73,27,706,486,157,342};
 auto image=[&](int x){int y=0;for(int b:basis){for(int j=0;j<x%3;j++)y=a[y][b];x/=3;}return y;};
 B images;for(int x=0;x<N;x++)images.set(image(x));assert(images.count()==N);
 for(int k=0;k<2;k++){
  S.back()=k?460:330;
  vector<int> remote={396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,k?299:388};
  vector<int> im;for(int x:remote)im.push_back(pr[image(x)]);
  assert(im==vector<int>({9,1,3,27,253,263,449,362,374,134,112,94,423,81,473,159,430,274,S.back()}));
  const vector<array<int,4>> rh={{0,1,350,377},{0,2,442,451},{0,3,321,483},{1,2,99,115},{1,3,52,351},{2,3,108,368}};
  set<string> H1,H2;for(auto h:rh)H1.insert(bits({pr[image(remote[h[0]])],pr[image(remote[h[1]])],pr[image(h[2])],pr[image(h[3])]}).to_string());
  for(auto h:six)H2.insert(bits({S[h[0]],S[h[1]],h[2],h[3]}).to_string());assert(H1==H2);
  B inside=bits(S),forbid=inside,owned;for(int s:S)forbid.set(neg[s]);forbid.set(0);
  vector<int>D={1,3,9,27,159,473,430,274,S.back()};B db=bits(D);set<P> used,cross;
  for(auto h:six){int x=S[h[0]],y=S[h[1]],z=h[2],w=h[3];B sh=bits({x,y,z,w}),plane=project(span(x,y)|translate(span(x,y),z)|translate(span(x,y),neg[z]));assert(plane.count()==13&&(plane&inside)==sh);B ns=plane&~sh;assert(!(ns&owned).any());owned|=ns;for(int i:{x,y,z,w})for(int j:{x,y,z,w})if(i<j)used.insert({i,j});}
  assert(owned.count()==54);
  for(int i=0;i<4;i++)for(int j=4;j<19;j++)if(!used.count(pairkey(S[i],S[j])))cross.insert(pairkey(S[i],S[j]));
  for(int i=14;i<19;i++)for(int j=i+1;j<19;j++)cross.insert(pairkey(S[i],S[j]));
  for(int i=17;i<19;i++)cross.insert(pairkey(S[4],S[i]));assert(cross.size()==48);
  vector<P> labs(cross.begin(),cross.end());vector<B> W0,L0;map<P,int> li;
  for(int l=0;l<48;l++){auto[x,y]=labs[l];li[{x,y}]=l;W0.push_back(span(x,y));L0.push_back(project(W0.back()));for(int z:{pr[a[x][y]],pr[sub(x,y)]}){assert(!owned[z]&&!inside[z]);owned.set(z);}}assert(owned.count()==150);
  vector<int>E;B pool;array<B,9> cm;vector<B> U(N),G(N);vector<vector<int>> forced(N,vector<int>(N,-2));
  for(int r=1;r<N;r++)if(!owned[pr[r]]&&!inside[pr[r]]){for(int d:D){U[r].set(a[r][d]);U[r].set(sub(r,d));}if(!(U[r]&forbid).any()){E.push_back(r);pool.set(r);cm[r/81].set(r);}}
  for(int r:E)for(int t:E)if(r<t){if(t==neg[r]||U[r][t]||U[r][neg[t]]||U[t][r]||U[t][neg[r]]||inside[pr[sub(r,t)]])continue;set<P> hit;
   for(int d:D)for(int z:{a[r][d],sub(r,d)})if(U[t][z])hit.insert(pairkey(d,pr[sub(z,t)]));int l=-1;
   if(!hit.empty()){if(hit.size()!=1||!li.count(*hit.begin()))continue;l=li[*hit.begin()];B w=translate(W0[l],r);assert(w[t]);if((w&forbid).any()||w[neg[r]]||w[neg[t]])continue;}
   G[r].set(t);G[t].set(r);forced[r][t]=forced[t][r]=l;
  }
  auto good=[&](B O,B W,B L){B g=pool;for(int r:E)if(O[r])g&=G[r];for(int r:E)if(g[r]&&(W[r]||W[neg[r]]||L[pr[r]]||(W&U[r]).any()))g.reset(r);return g|O;};
  vector<Host> hs;vector<vector<int>> touch(N);
  auto make=[&](B I,B O,B W,B L,int l){int n=hs.size();hs.push_back({I,O,W,L,good(O,W,L),l});for(int r:E)if(O[r])touch[r].push_back(n);};
  for(int l=0;l<48;l++){auto[x,y]=labs[l];for(int r:E){B w=translate(W0[l],r);if((w&forbid).any()||w[neg[r]])continue;for(int i:{x,neg[x]})for(int j:{y,neg[y]}){int t=a[r][a[i][j]];if(t<=r||!G[r][t]||w[neg[t]]||(forced[r][t]>=0&&forced[r][t]!=l))continue;make(bits({x,y}),bits({r,t}),w,L0[l],l);}}}
  for(int r:E)for(int t:E)if(r<t&&forced[r][t]==-1)for(int d:{159,473,430})for(int s:{d,neg[d]}){int u=sub(s,a[r][t]);if(u<=t||forced[r][u]!=-1||forced[t][u]!=-1)continue;B w0=span(sub(t,r),sub(u,r)),l=project(w0),i=bits({d});if(w0.count()!=9)continue;assert(l[d]);if((l&~i&(inside|owned)).any())continue;B w=translate(w0,r);if((w&forbid).any()||w[neg[r]]||w[neg[t]]||w[neg[u]])continue;make(i,bits({r,t,u}),w,l,-1);}
  // Only the two selected points in cell zero need anchor variables.
  {set<string> seen;for(int r:E)if(r<162)for(int t=1;t<N;t++)if(pr[t]==t){B w=span(r,t),l=project(w);if(w.count()!=9||(l&owned).any()||!seen.insert(l.to_string()).second)continue;
    B g=pool;for(int u:E)if((w&U[u]).any())g.reset(u);
    // Anchor may contain several nonanchor positives; only fixed inside marks are designated.
    int id=hs.size();hs.push_back({inside&l,{},w,l,g,-2});for(int u:E)if(u<162&&w[u]&&g[u])touch[u].push_back(id);
  }}
  auto viable=[&](B p,B y){if((y&~p).any())return false;for(B c:cm){B x=y&c,b=p&c;if(x.count()>2||b.count()<2)return false;bool ok=false;for(int r:E)if(b[r]&&(x.none()||x[r])){B t=G[r]&b;if(x.count()==2)t&=x;if(t.any()){ok=true;break;}}if(!ok)return false;}return true;};
  auto test=[&](vector<int> code,int n,bool uniform){B X=bits(code),allowed=pool;int cell=code[0]/81;int s=code.size();for(int r:code)allowed&=G[r]|bits({r});if(!uniform&&n==9)allowed=(allowed&~cm[cell])|X;
   if(uniform){for(B c:cm)if((X&c).count()==2)allowed&=~c|X;
     for(int r:code)for(int t:code)if(r<t&&forced[r][t]>=0){int l=forced[r][t];allowed&=good(bits({r,t}),translate(W0[l],r),L0[l]);}
     if(!viable(allowed,X))return false;
   }
   vector<int> ch;for(int r:code)ch.insert(ch.end(),touch[r].begin(),touch[r].end());sort(ch.begin(),ch.end());ch.erase(unique(ch.begin(),ch.end()),ch.end());
   vector<int> hi;vector<vector<int>> dom(s*(n+uniform));
   for(int h:ch){auto &o=hs[h];if((X&~o.good).any()||(o.O&~allowed).any())continue;if(o.label==-2&&!uniform)continue;if(n==4&&o.label<0)continue;if(uniform&&!viable(allowed&o.good,X|o.O))continue;if(o.label==-2){bool bad=false;for(int r:code)for(int t:code)if(r<t&&o.W[r]&&o.W[t]&&forced[r][t]>=0)bad=true;if(bad)continue;}
    vector<int> slots;for(int j=0;j<s;j++){if(o.label==-2){if(o.W[code[j]])slots.push_back(n*s+j);}else if(o.O[code[j]])for(int d=0;d<n;d++)if(o.I[D[d]])slots.push_back(d*s+j);}if(slots.empty())continue;int id=hi.size();hi.push_back(h);for(int z:slots)dom[z].push_back(id);}
   for(auto &v:dom)if(v.empty())return false;
   int m=hi.size();vector<vector<unsigned char>> rel(m,vector<unsigned char>(m));for(int i=0;i<m;i++)for(int j=i;j<m;j++){auto &u=hs[hi[i]],&v=hs[hi[j]];B com=u.O&v.O,ci=u.I&v.I,w=com;
    if(u.label==-2&&v.label==-2){w.set(0);ci.reset();}
    else if(u.label==-2)w=v.O&u.W;
    else if(v.label==-2)w=u.O&v.W;bool ok=i==j||(!(u.label>=0&&u.label==v.label)&&com.count()<=1&&ci.count()<=1&&!(u.W&v.W&~w).any()&&!(u.L&v.L&~ci).any()&&!(u.O&~v.good).any()&&!(v.O&~u.good).any());if(ok&&i!=j&&((u.label==-2)!=(v.label==-2))&&w.count()+ci.count()>1)ok=false;if(ok&&uniform)for(B c:cm)if(((X|u.O|v.O)&c).count()>2)ok=false;rel[i][j]=rel[j][i]=ok;}
   auto search=[&](auto&&self,vector<vector<int>> ds)->bool{bool change=true;while(change){change=false;B p=allowed,y=X;set<int> fixed;for(auto &v:ds){if(v.empty())return false;if(v.size()==1)fixed.insert(v[0]);}if(uniform){map<int,int> quota;for(int i:fixed){auto &o=hs[hi[i]];p&=o.good;y|=o.O;if(o.label==-1)for(int d:D)if(o.I[d]&&++quota[d]>2)return false;}if(!viable(p,y))return false;for(int h:fixed){auto &o=hs[hi[h]];if(o.label==-2&&o.I.count()+(y&o.W).count()>3)return false;}for(B c:cm)if((y&c).count()==2)p&=~c|y;}
     for(int i=0;i<(int)ds.size();i++){auto &v=ds[i];auto old=v.size();v.erase(remove_if(v.begin(),v.end(),[&](int h){auto &o=hs[hi[h]];if(uniform&&((o.O&~p).any()||(y&~o.good).any()))return true;for(int j=0;j<(int)ds.size();j++)if(i!=j){bool ok=false;for(int g:ds[j])if(rel[h][g]){ok=true;break;}if(!ok)return true;}return false;}),v.end());if(v.empty())return false;if(v.size()!=old)change=true;}}
    int b=-1;for(int i=0;i<(int)ds.size();i++)if(ds[i].size()>1&&(b<0||ds[i].size()<ds[b].size()))b=i;if(b<0)return true;auto v=ds[b];for(int i:v){ds[b]={i};if(self(self,ds))return true;}return false;};return search(search,dom);
  };
  for(int s:{4,3}){long long total=0,cap=0,witness=0,final=0;for(int c=0;c<9;c++){vector<int>x;auto gen=[&](auto&&self,int start)->void{if((int)x.size()==s){total++;for(int r:x)for(int t:x)for(int u:x)if(r<t&&t<u&&!a[a[r][t]][u]){cap++;return;}if(!test(x,4,false))return;witness++;if(s==3&&test(x,9,false))final++;return;}for(int r:E)if(r>=start&&r/81==c){bool ok=true;for(int t:x)if(!G[r][t])ok=false;if(ok){x.push_back(r);self(self,r+1);x.pop_back();}}};gen(gen,0);}cout<<"CELL "<<k<<' '<<s<<' '<<total<<' '<<cap<<' '<<witness<<' '<<final<<endl;assert(s==4?witness==0:final==0);}
  long long total=0,witness=0,expanded=0,remain=0;for(int r:E)if(r<81)for(int t:E)if(t>r&&t<81&&G[r][t]){total++;bool ok=test({r,t},9,true);witness+=ok;if(ok){cerr<<"PAIR-WITNESS "<<k<<' '<<r<<' '<<t<<endl;
    for(int u:E)if(u>=81&&u<162&&G[r][u]&&G[t][u])for(int v:E)if(v>u&&v<162&&G[r][v]&&G[t][v]&&G[u][v]){expanded++;bool b=test({r,t,u,v},9,true);remain+=b;if(b)cerr<<"DOUBLE-PAIR-WITNESS "<<k<<' '<<r<<' '<<t<<' '<<u<<' '<<v<<endl;}
   }}cout<<"PAIR "<<k<<' '<<total<<' '<<witness<<' '<<expanded<<' '<<remain<<endl;
 }
}
