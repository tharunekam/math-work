#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using Mat=vector<V>;
int mod(int x){x%=3;return x<0?x+3:x;}
V plusv(V a,const V& b,int k=1){assert(a.size()==b.size());for(int i=0;i<(int)a.size();i++)a[i]=mod(a[i]+k*b[i]);return a;}
V scale(V a,int k){for(int& x:a)x=mod(x*k);return a;}
int dot(const V&a,const V&b,bool signedform=true){int s=0;for(int i=0;i<(int)a.size();i++)s+=a[i]*b[i]*(signedform&&i==13?-1:1);return mod(s);}
Mat rref(Mat A,int n,vector<int>*pv=nullptr){int r=0;for(int j=0;j<n;j++){int k=r;while(k<(int)A.size()&&!A[k][j])k++;if(k==(int)A.size())continue;swap(A[k],A[r]);A[r]=scale(A[r],A[r][j]);for(int i=0;i<(int)A.size();i++)if(i!=r&&A[i][j])A[i]=plusv(A[i],A[r],-A[i][j]);if(pv)pv->push_back(j);r++;}A.resize(r);return A;}
Mat ker(Mat A,int n){vector<int> p;A=rref(A,n,&p);Mat N;for(int i=0;i<n;i++)if(find(p.begin(),p.end(),i)==p.end()){V v(n);v[i]=1;for(int j=0;j<(int)p.size();j++)v[p[j]]=mod(-A[j][i]);N.push_back(v);}return N;}
V lin(const Mat& A,const V& c,int n=14){V v(n);assert(A.size()==c.size());for(int i=0;i<(int)c.size();i++)if(c[i])v=plusv(v,A[i],c[i]);return v;}
Mat perp(const Mat& B,const Mat& W){Mat A;for(auto& w:W){V a;for(auto& b:B)a.push_back(dot(w,b));A.push_back(a);}Mat N;for(auto& c:ker(A,B.size()))N.push_back(lin(B,c));return N;}
int power3(int n){int a=1;while(n--)a*=3;return a;}
V digits(int x,int n){V a(n);for(int&i:a){i=x%3;x/=3;}return a;}
V iso(const Mat& B,bool reverse){int n=B.size();for(int i=1;i<power3(n);i++){int j=reverse?power3(n)-i:i;V v=lin(B,digits(j,n));if(!dot(v,v))return v;}throw runtime_error("no isotropic vector");}
// Split a hyperbolic pair, modifying remaining prescribed isotropic vectors by projection.
pair<V,V> split(Mat& B,V u,Mat* todo,bool reverse){assert(!dot(u,u));V v;for(int i=0;i<(int)B.size();i++){const auto& b=B[reverse?B.size()-1-i:i];if(dot(u,b)){v=scale(b,dot(u,b));break;}}assert(!v.empty());v=plusv(v,u,-2*dot(v,v));assert(dot(u,v)==1&&!dot(v,v));B=perp(B,{u,v});if(todo)for(V&w:*todo){assert(!dot(w,u));w=plusv(w,u,-dot(w,v));}return {u,v};}
// all RREF subspaces of F3^m (each once)
void allsub(int m,const function<void(const Mat&)>& fn){for(int mask=0;mask<(1<<m);mask++){V p;for(int j=0;j<m;j++)if(mask>>j&1)p.push_back(j);Mat A(p.size(),V(m));vector<pair<int,int>> pos;for(int i=0;i<(int)p.size();i++){A[i][p[i]]=1;for(int j=p[i]+1;j<m;j++)if(!(mask>>j&1))pos.emplace_back(i,j);}for(int z=0;z<power3(pos.size());z++){int t=z;for(auto [i,j]:pos){A[i][j]=t%3;t/=3;}fn(A);}}}
// inverse dual of y basis; xdual[i] dot ybasis[j] = delta_ij.
Mat dual(const Mat& A){int m=A.size();Mat B(m,V(2*m));for(int i=0;i<m;i++){for(int j=0;j<m;j++)B[i][j]=A[i][j];B[i][m+i]=1;}B=rref(B,2*m);assert(B.size()==(size_t)m);Mat out(m,V(m));for(int i=0;i<m;i++)for(int j=0;j<m;j++){assert(B[i][j]==(i==j));out[i][j]=B[j][m+i];} // correct? A * vector = e_i => column i of inverse. out[i][j]=inverse[j][i]
return out;}
using Host=array<int,4>;
struct Case{array<int,3> state;vector<Host> hosts;vector<int> pure;Mat rel;};
array<array<array<int,2>,2>,3> pairs={{{{{0,1},{2,3}}},{{{0,2},{1,3}}},{{{0,3},{1,2}}}}};
Case makecase(array<int,3> s){Case c;c.state=s;int l=4;for(int g=0;g<3;g++){auto p=pairs[g];if(s[g]==0){c.hosts.push_back({p[0][0],p[0][1],l,l+1});c.hosts.push_back({p[1][0],p[1][1],l,l+2});c.pure.push_back(2*g);c.pure.push_back(2*g+1);}else{int a=s[g]-1,b=1-a;Host h0={p[a][0],p[a][1],l,l+1},h1={p[b][0],p[b][1],l+2,-1};if(a==0){c.hosts.push_back(h0);c.hosts.push_back(h1);}else{c.hosts.push_back(h1);c.hosts.push_back(h0);}c.pure.push_back(2*g+a);}l+=3;}assert(l==13);for(int i:c.pure){V d(14);for(int j:c.hosts[i]){assert(j>=0);d[j]=1;}c.rel.push_back(d);}for(auto&d:c.rel)for(auto&e:c.rel)assert(dot(d,e)==1);return c;}
int enc(const V& a){int z=0,p=1;for(int x:a){z+=p*x;p*=3;}return z;}
int addtab[729][729];int normtab[729];
void init(){for(int i=0;i<729;i++){V a=digits(i,6);normtab[i]=min(i,enc(scale(a,2)));for(int j=0;j<729;j++){int x=i,y=j,z=0,p=1;for(int k=0;k<6;k++){z+=((x%3+y%3)%3)*p;p*=3;x/=3;y/=3;}addtab[i][j]=z;}}}
int neg(int x){return addtab[x][x];}
bitset<729> plane(int a,int b,int c){bitset<729>B;for(int x:{0,a,neg(a)})for(int y:{0,b,neg(b)})for(int z:{0,c,neg(c)}){int t=addtab[addtab[x][y]][z];if(t)B.set(normtab[t]);}return B;}
struct Count{long long all=0,cap=0,host=0,secant=0,complete=0,secantcomplete=0,full19=0;array<long long,5> k{};};
void check(const Case& cs,const Mat& C,Count& cnt){cnt.all++;assert(C.size()==6);array<int,14>x;bitset<729>S;for(int j=0;j<14;j++){int p=1,z=0;for(auto&r:C){z+=p*r[j];p*=3;}if(j==13)z=neg(z);x[j]=z;int y=normtab[z];if(!y||S.test(y))return;S.set(y);}for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)if(S.test(normtab[addtab[x[i]][x[j]]])||S.test(normtab[addtab[x[i]][neg(x[j])]]))return;cnt.cap++;
array<bitset<729>,6> P;array<bitset<729>,6> marks;for(int h=0;h<6;h++){auto H=cs.hosts[h];P[h]=plane(x[H[0]],x[H[1]],x[H[2]]);assert(P[h].count()==13);for(int i:H)if(i>=0)marks[h].set(normtab[x[i]]);if((P[h]&S)!=marks[h])return;}for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if((P[i]&P[j])!=(marks[i]&marks[j]))return;cnt.host++;
// In a hyperplane avoiding the anchor the six pair hosts are all contained hosts.
// Every used pair involving A outside those hosts must determine a different host;
// its two nonshort secant points cannot occur in a contained host or another such secant.
bitset<729> occupied;for(auto &q:P)occupied|=q;
auto secants=[&](const bitset<729>& R){auto used=occupied;for(int a=0;a<4;a++)for(int b=1;b<729;b++)if(R.test(b)&&b!=normtab[x[a]]){if(b==normtab[x[0]]&&a>0)continue;bool lower=false;for(int i=0;i<a;i++)if(b==normtab[x[i]])lower=true;if(lower)continue;bool inside=false;for(int h=0;h<6;h++)if(P[h].test(normtab[x[a]])&&P[h].test(b))inside=true;if(inside)continue;int u=normtab[addtab[x[a]][b]],v=normtab[addtab[x[a]][neg(b)]];if(!u||!v||u==v||used.test(u)||used.test(v))return false;used.set(u);used.set(v);}return true;};
if(!secants(S))return;cnt.secant++;
// For mixed hosts choose a fourth short from the four signed quadrangle completions.
vector<V> choices;for(int h=0;h<6;h++)if(cs.hosts[h][3]==-1){auto H=cs.hosts[h];V a;for(int u:{1,2})for(int v:{1,2}){int z=addtab[addtab[x[H[0]]][u==1?x[H[1]]:neg(x[H[1]])]][v==1?x[H[2]]:neg(x[H[2]])];a.push_back(normtab[z]);}sort(a.begin(),a.end());assert(set<int>(a.begin(),a.end()).size()==4);choices.push_back(a);}
// A complete anchor-avoiding rank-six profile has 19 positive marks in E.
// In the surviving disconnected patterns exactly three T marks are in the six
// contained hosts; the two other T marks are in no contained residual host.
// All five T pairs, and both pairs (y, extra T), must be used residual pairs.
// Verify the exact cap extension and the forced nonshort secant packing.
auto capadd=[&](const bitset<729>& R,int z){if(!z||R.test(z))return false;for(int w=1;w<729;w++)if(R.test(w)&&(R.test(normtab[addtab[z][w]])||R.test(normtab[addtab[z][neg(w)]])))return false;return true;};
auto endpoints=[&](int a,int b){return array<int,2>{normtab[addtab[a][b]],normtab[addtab[a][neg(b)]]};};
auto addpair=[&](bitset<729>& used,int a,int b){auto uv=endpoints(a,b);if(!uv[0]||!uv[1]||uv[0]==uv[1]||used.test(uv[0])||used.test(uv[1]))return false;used.set(uv[0]);used.set(uv[1]);return true;};
auto fulltest=[&](const bitset<729>& R,const V& T){if(T.size()!=3)return false;bitset<729> used=occupied;
for(int a=0;a<4;a++)for(int b=1;b<729;b++)if(R.test(b)&&b!=normtab[x[a]]){bool lower=false;for(int i=0;i<a;i++)if(b==normtab[x[i]])lower=true;if(lower)continue;bool inside=false;for(int h=0;h<6;h++)if(P[h].test(normtab[x[a]])&&P[h].test(b))inside=true;if(inside)continue;if(!addpair(used,x[a],b))return false;}
for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(!addpair(used,T[i],T[j]))return false;
struct Extra{int q;bitset<729> ends;};vector<Extra> extras;
for(int q=1;q<729;q++)if(normtab[q]==q&&!used.test(q)&&capadd(R,q)){bitset<729> e;bool ok=true;for(int a=0;a<4;a++)if(!addpair(e,q,x[a]))ok=false;for(int t:T)if(!addpair(e,q,t))ok=false;if(!addpair(e,q,x[13]))ok=false;if(ok&&!(e&used).any())extras.push_back({q,e});}
for(int i=0;i<(int)extras.size();i++)for(int j=i+1;j<(int)extras.size();j++){auto a=extras[i],b=extras[j];if((a.ends&b.ends).any())continue;if(a.ends.test(b.q)||b.ends.test(a.q))continue;auto ep=endpoints(a.q,b.q);if(R.test(ep[0])||R.test(ep[1]))continue;auto E=used|a.ends|b.ends;if(E.test(ep[0])||E.test(ep[1]))continue;return true;}return false;};
bool any=false,full=false;V chosen;function<void(int,bitset<729>)> dfs=[&](int k,bitset<729> R){if(full)return;if(k==(int)choices.size()){if(secants(R)){any=true;if(fulltest(R,chosen))full=true;}return;}for(int z:choices[k])if(capadd(R,z)){auto Q=R;Q.set(z);chosen.push_back(z);dfs(k+1,Q);chosen.pop_back();}};dfs(0,S);if(any)cnt.secantcomplete++;if(full)cnt.full19++;
}
Count run(const Case& cs,bool reverse){Mat W;for(int j=1;j<(int)cs.rel.size();j++)W.push_back(plusv(cs.rel[j],cs.rel[0],-1));assert(rref(W,14).size()==W.size());Mat B(14,V(14));for(int i=0;i<14;i++)B[i][i]=1;B=perp(B,{cs.rel[0]});Mat todo=W;while(!todo.empty()){V u=todo.front();todo.erase(todo.begin());split(B,u,&todo,reverse);}int m=(B.size()-1)/2;Mat xb,yb;for(int j=0;j<m;j++){auto [x,y]=split(B,iso(B,reverse),nullptr,reverse);xb.push_back(x);yb.push_back(y);}assert(B.size()==1);V z=B[0];int delta=dot(z,z);assert(delta);for(int i=0;i<m;i++)for(int j=0;j<m;j++){assert(dot(xb[i],yb[j])==(i==j));assert(!dot(xb[i],xb[j])&&!dot(yb[i],yb[j]));}
Count cnt;allsub(m,[&](const Mat& R){int k=R.size();Mat Y=R;for(int i=0;i<m;i++){V e(m);e[i]=1;Mat Z=Y;Z.push_back(e);if(rref(Z,m).size()>Y.size())Y.push_back(e);}assert(Y.size()==(size_t)m);Mat X=dual(Y);for(int i=0;i<m;i++)for(int j=0;j<m;j++)assert(dot(X[i],Y[j],false)==(i==j));Mat XX,YY;for(int i=0;i<m;i++){XX.push_back(lin(xb,X[i]));YY.push_back(lin(yb,Y[i]));}Mat C=W;for(int i=0;i<k;i++)C.push_back(YY[i]);int n=m-k;vector<pair<int,int>> off;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)off.emplace_back(i,j);for(int t=0;t<power3(n);t++){V c=digits(t,n);for(int s=0;s<power3(off.size());s++){Mat M(n,V(n));for(int i=0;i<n;i++)M[i][i]=mod(-2*delta*c[i]*c[i]);int a=s;for(auto [i,j]:off){M[i][j]=a%3;a/=3;M[j][i]=mod(-delta*c[i]*c[j]-M[i][j]);}Mat G=C;for(int i=0;i<n;i++){V v=plusv(XX[k+i],z,c[i]);for(int j=0;j<n;j++)v=plusv(v,YY[k+j],M[i][j]);G.push_back(v);}assert(G.size()==6); // check construction on a sparse sample (full exact test of cap uses the computed basis)
if(cnt.all%1024==0){assert(rref(G,14).size()==6);for(auto&u:G){assert(!dot(u,cs.rel[0]));for(auto&v:G)assert(!dot(u,v));}}
check(cs,G,cnt);cnt.k[k]++;}}});return cnt;}
int main(int argc,char**argv){bool reverse=argc>1;init();for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){// two choices per disconnected group; exploit only A permutation orbits, but enumerate all 27 patterns for completeness.
Case cs=makecase({a,b,c});auto cnt=run(cs,reverse);int s=(a==0)+(b==0)+(c==0);long long expected=1;for(int i=1;i<=4-s;i++)expected*=power3(i)+1;assert(cnt.all==expected);cout<<a<<b<<c<<" all "<<cnt.all<<" cap "<<cnt.cap<<" hosts "<<cnt.host<<" secant "<<cnt.secant<<" mixed-cap-secant "<<cnt.secantcomplete<<" full19 "<<cnt.full19<<" by-k";for(auto k:cnt.k)cout<<" "<<k;cout<<endl;}}
