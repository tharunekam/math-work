#include <bits/stdc++.h>
using namespace std;
using U=uint64_t; using V=array<int,3>;
int pc(U x){return __builtin_popcountll(x);}
int mod(int x){return (x%3+3)%3;}
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
U C[53][11];
U rankMask(U x){U r=0;int j=1;while(x){int i=__builtin_ctzll(x);x&=x-1;r+=C[i][j++];}return r;}
vector<array<int,52>> maps;
vector<U> orbit(U d){vector<U> out;for(auto &g:maps){U y=0,z=d;while(z){int i=__builtin_ctzll(z);z&=z-1;y|=1ull<<g[i];}out.push_back(y);}sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return out;}
int main(int argc,char**argv){assert(argc==2);vector<V> pts;vector<int> pg;
for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);
for(int m=0;m<8192;m++)if(pc(m)==3){vector<V> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);if(!mod(det(q[0],q[1],q[2])))pg.push_back(m);}assert(pg.size()==52);
for(V a:pts)for(V b:pts)for(V c:pts)if(mod(det(a,b,c)))for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){array<int,13> perm{};int used=0;for(int i=0;i<13;i++){V q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int &x:q)x=mod(x*v);auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();used|=1<<perm[i];}assert(pc(used)==13);array<int,52> g{};U seen=0;for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();seen|=1ull<<g[i];}assert(pc(seen)==52);maps.push_back(g);}assert((maps.size()==5616&&set<array<int,52>>(maps.begin(),maps.end()).size()==5616));
for(int i=0;i<=52;i++){C[i][0]=1;for(int j=1;j<=min(i,10);j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}assert(C[52][6]==20358520);
// Dense membership for small sizes; hash membership for sizes 9 and 10.
vector<bool> prev(C[52][6]);unordered_set<U> prevSparse;vector<U> reps;U labelled=0;int feasible=0,unknown=0;ifstream in(argv[1]);assert(in);string line;
while(getline(in,line)){if(line.rfind("seed=",0)!=0)continue;unsigned long long d,n,nn;int rows,status;assert(sscanf(line.c_str(),"seed=%llu orbit=%llu rows=%d status=%d nodes=%llu",&d,&n,&rows,&status,&nn)==5);assert(pc(d)==6);assert(status==1||status==-1);(status==1?feasible:unknown)++;auto orb=orbit(d);assert(orb.size()==n&&orb.front()==d);for(U y:orb){U r=rankMask(y);assert(!prev[r]);prev[r]=true;}labelled+=n;reps.push_back(d);}
assert(reps.size()==1447&&labelled==6765252&&feasible==561&&unknown==886);cout<<"size=6 reps="<<reps.size()<<" labelled="<<labelled<<" feasible="<<feasible<<" unknown="<<unknown<<endl;
for(int size=7;size<=10;size++){
 vector<bool> next;unordered_set<U> nextSparse;if(size<=8)next.resize(C[52][size]);
 auto hasPrev=[&](U d){return size<=9?bool(prev[rankMask(d)]):prevSparse.count(d)!=0;};
 auto hasNext=[&](U d){return size<=8?bool(next[rankMask(d)]):nextSparse.count(d)!=0;};
 auto addNext=[&](U d){if(size<=8){U r=rankMask(d);assert(!next[r]);next[r]=true;}else assert(nextSparse.insert(d).second);};
 vector<U> nextReps;U attempts=0,already=0,rejected=0,total=0;
 for(U d:reps)for(int i=0;i<52;i++)if(!(d>>i&1)){
   U e=d|(1ull<<i);++attempts;if(hasNext(e)){++already;continue;}bool ok=true;for(U z=e;z;z&=z-1)if(!hasPrev(e^(z&-z))){ok=false;break;}if(!ok){++rejected;continue;}
   auto orb=orbit(e);for(U y:orb)addNext(y);nextReps.push_back(orb.front());total+=orb.size();
 }
 sort(nextReps.begin(),nextReps.end());assert(adjacent_find(nextReps.begin(),nextReps.end())==nextReps.end());assert(attempts==already+rejected+nextReps.size());
 cout<<"size="<<size<<" reps="<<nextReps.size()<<" labelled="<<total<<" attempts="<<attempts<<" already="<<already<<" rejected="<<rejected<<endl;
 if(size==10)for(U d:nextReps)cout<<"seed="<<d<<" orbit="<<orbit(d).size()<<'\n';
 reps.swap(nextReps);prev.swap(next);prevSparse.swap(nextSparse);
}
}
