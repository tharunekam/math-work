#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;
int pc(U x){return __builtin_popcountll(x);}int low(U x){return __builtin_ctzll(x);} int lowW(W x){return U(x)?low(U(x)):64+low(U(x>>64));}
// Build points as four coordinates, lines from all projective pair spans.
array<int,4> v(int i){return {i%3,i/3%3,i/9%3,i/27%3};}int enc(array<int,4>a){return a[0]+3*a[1]+9*a[2]+27*a[3];}int proj(array<int,4>a){auto b=a;for(int &x:b)x=(2*x)%3;return min(enc(a),enc(b));}
vector<int> pts;map<int,int> ix;vector<U> lines,inside,outside;U all;
U B(int a){return 1ULL<<ix.at(a);} U span(int a,int b){auto x=v(a),y=v(b);U out=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i||j){array<int,4>z;for(int k=0;k<4;k++)z[k]=(i*x[k]+j*y[k])%3;out|=B(proj(z));}return out;}
vector<W> adj;long long nodes=0;
bool clique(W p,int need){++nodes;if(!need)return true;vector<int> order,col;int c=0;W un=p;while(un){++c;W q=un;while(q){int u=lowW(q);W bit=W(1)<<u;order.push_back(u);col.push_back(c);un^=bit;q&=~(bit|adj[u]);}}for(int i=(int)order.size()-1;i>=0;i--){if(col[i]<need)return false;int u=order[i];if(clique(p&adj[u],need-1))return true;p&=~(W(1)<<u);}return false;}
bool test(vector<U> f,int need){assert(f.size()<128);adj.assign(f.size(),0);for(unsigned i=0;i<f.size();i++)for(unsigned j=0;j<i;j++)if(!(f[i]&f[j])){adj[i]|=W(1)<<j;adj[j]|=W(1)<<i;}return clique((W(1)<<f.size())-1,need);}
vector<U> caps;
void enumerate(U s,int pos){caps.push_back(s);for(int j=pos;j<40;j++){U t=1ULL<<j;if(s&t)continue;bool ok=true;for(U l:lines)if((l&t)&&pc(l&s)>=2){ok=false;break;}if(ok)enumerate(s|t,j+1);}}
int main(){for(int i=1;i<81;i++)if(proj(v(i))==i){ix[i]=pts.size();pts.push_back(i);}assert(pts.size()==40);all=(1ULL<<40)-1;set<U> ls;for(int a:pts)for(int b:pts)if(a<b)ls.insert(span(a,b));for(U l:ls){lines.push_back(l);if(l<1ULL<<13)inside.push_back(l);else outside.push_back(l);}assert(inside.size()==13&&outside.size()==117);
for(int n:{3,4}){U base=B(1)|B(3)|B(9)|(n==4?B(13):0);caps={base};enumerate(base|B(27),ix[27]+1);cerr<<"caps "<<n<<" "<<caps.size()<<endl;for(int b:{3,4}){map<vector<int>,int> hist;for(unsigned m=0;m<8192;m++)if(__builtin_popcount(m)==b){U used=0;bool good=true;for(int j=0;j<13;j++)if(m>>j&1){U f=inside[j]&~base;if(used&f)good=false;used|=f;}if(!good)continue;vector<int> best(11,-1);for(U cap:caps){int sz=pc(cap);assert(sz<=10);if(best[sz]==15)continue;vector<U> fs;for(U l:outside)if(!((l&~cap)&used))fs.push_back(l&~cap);for(int goal=15;goal>=14;goal--){if(best[sz]>=goal)break;if(test(fs,goal-b)){best[sz]=goal;break;}}}hist[best]++;}cout<<"n="<<n<<" b="<<b<<" patterns=";int p=0;for(auto [k,c]:hist)p+=c;cout<<p<<endl;for(auto [k,c]:hist){cout<<c<<":";for(int i=n;i<=10;i++)cout<<" "<<k[i];cout<<endl;}}}cerr<<"clique nodes "<<nodes<<endl;
}
