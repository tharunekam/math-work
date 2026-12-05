#include <bits/stdc++.h>
using namespace std; constexpr int N=729; int add[N][N],neg[N];
int sub(int x,int y){return add[x][neg[y]];}int sum(int x,int y,int z){return add[add[x][y]][z];}
int dir(int x){return min(x,neg[x]);}int bits[6]={1,3,9,27,81,243};
struct State{array<int,N> f,owner; array<bool,N> islong; vector<int> shorts;vector<array<int,3>> orbits;State(){f.fill(-1);owner.fill(-1);islong.fill(false);}};
bool markshort(State &s,int a){a=dir(a);if(a==0||s.islong[a]||(s.f[a]!=-1&&s.f[a]!=0))return false;if(s.f[a]==0)return true;for(int b:s.shorts)if(s.f[dir(add[a][b])]==0||s.f[dir(sub(a,b))]==0)return false;s.f[a]=s.f[neg[a]]=0;s.shorts.push_back(a);return true;}
bool line(State&s,int x,int y,int z,bool distinctsupport=false){if(x==y||x==z||y==z)return false;int a=sub(y,x),b=sub(z,x),t=sum(x,y,z);if(t==0)return markshort(s,a);array<int,3> ds={dir(a),dir(b),dir(sub(a,b))};sort(ds.begin(),ds.end());if(ds[0]==ds[1]||ds[1]==ds[2])return false;int hole=dir(t); // since translated by -x
for(int d:ds)if(s.f[d]>=0&&s.f[d]!=t)return false;
if(s.f[hole]==0)return false;
if(s.f[ds[0]]>=0){return all_of(ds.begin(),ds.end(),[&](int d){return s.f[d]==t;});}
for(int d:ds)if(s.f[d]>=0)return false;
if(distinctsupport){for(int d:ds)if(s.islong[d])return false;if(s.islong[hole])return false;}
for(int d:ds){s.f[d]=s.f[neg[d]]=t;s.islong[d]=true;}s.islong[hole]=true;s.orbits.push_back(ds);return true;}
int third(State&s,int x,int y){int f=s.f[sub(y,x)];return f<0?-1:add[neg[add[x][y]]][f];}
vector<int> seeds;
int propagate(State&s,vector<int>&P){array<bool,N> seen{};for(int x:P)seen[x]=true;auto put=[&](int x){if(!seen[x]){seen[x]=true;P.push_back(x);return true;}return false;};bool changed=true;while(changed){changed=false;
for(size_t i=0;i<P.size();i++){for(size_t j=0;j<i;j++){int z=third(s,P[i],P[j]);if(z>=0){changed|=put(z);if(P.size()>27)return 1;}}}
array<array<int,3>,N> origins{};array<int,N> count{};
for(int x:P)for(int y:P)if(x!=y){int d=sub(y,x);if(++count[d]>3)return 2;origins[d][count[d]-1]=x;}
for(int d=1;d<N;d++)if(count[d]>=2){auto a=origins[d];int z=third(s,a[0],a[1]);if(count[d]==3){int old=s.orbits.size()+s.shorts.size();if(!line(s,a[0],a[1],a[2]))return 3;changed|=(int(s.orbits.size()+s.shorts.size())!=old);}
else if(z>=0){changed|=put(z);changed|=put(add[z][d]);if(P.size()>27)return 1;}}
}return 0;}
int main(){for(int i=0;i<N;i++)for(int j=0;j<N;j++){int x=i,y=j,r=0,p=1;for(int k=0;k<6;k++,p*=3){r+=((x%3+y%3)%3)*p;x/=3;y/=3;}add[i][j]=r;}for(int i=0;i<N;i++)neg[i]=add[i][i];State base;int a=1,b=3,c=9,d=27,g=add[a][c],h=add[b][d],delta=add[g][h];if(!line(base,0,a,b,true)||!line(base,0,c,d,true))abort();for(int u:{add[sub(a,b)][sub(c,d)],sub(sub(a,b),sub(c,d)),add[b][d],sub(b,d)})if(!markshort(base,u))abort();for(int x:{0,a,b})for(int y:{0,c,d})seeds.push_back(add[x][y]);seeds.push_back(neg[delta]);seeds.push_back(neg[h]);
map<int,int> outcomes,first;map<int,int> hist;int tested=0;vector<tuple<int,int,int>> survivors;for(int p=0;p<=81;p++){State st=base;if(p==0||p==g||p==neg[g]){first[4]++;continue;}if(!line(st,0,g,p,true)){first[5]++;continue;} // no repeated support with A/B
vector<int> P=seeds;int err=propagate(st,P);if(err){first[err]++;continue;}
// IMPORTANT: propagate may infer D through 0,-delta. Test q across its original normalized domain, and must respect inferred assignments.
int maxq=p<81?81:243;for(int q=0;q<=maxq;q++){tested++;if(q==0||q==neg[delta]||q==delta){outcomes[4]++;continue;}State now=st; // require C/D support disjoint, even if D already inferred
int u=neg[delta],v=q;set<int> D={dir(u),dir(v),dir(sub(u,v)),dir(add[u][v])};set<int>C={dir(g),dir(p),dir(sub(g,p)),dir(add[g][p])};set<int> AB={dir(a),dir(b),dir(sub(a,b)),dir(add[a][b]),dir(c),dir(d),dir(sub(c,d)),dir(add[c][d])};bool ok=true;for(int x:D)if(x==0||C.count(x)||AB.count(x))ok=false;if(!ok){outcomes[5]++;continue;}
if(!line(now,0,u,v)){outcomes[6]++;continue;}auto Q=P;int err2=propagate(now,Q);outcomes[err2]++;if(!err2){hist[Q.size()]++;survivors.emplace_back(p,q,Q.size());}}}
cout<<"p outcomes ";for(auto [k,v]:first)cout<<k<<":"<<v<<" ";cout<<"\nq tested "<<tested<<" outcomes ";for(auto [k,v]:outcomes)cout<<k<<":"<<v<<" ";cout<<"\nsize hist ";for(auto [k,v]:hist)cout<<k<<":"<<v<<" ";cout<<"\n";for(auto [p,q,s]:survivors)if(survivors.size()<200||p<81)cout<<p<<" "<<q<<" "<<s<<"\n";
}
