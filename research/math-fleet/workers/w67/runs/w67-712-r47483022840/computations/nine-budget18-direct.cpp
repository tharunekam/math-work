#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using W=__uint128_t; using V=array<int,3>;
int pc(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
int mod(int x){return (x%3+3)%3;}
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
struct Hash{size_t operator()(W a)const{return hash<U>{}((U)a)^(hash<U>{}((U)(a>>64))*0x9e3779b97f4a7c15ULL);}};
vector<W> opts,coexist;vector<vector<W>> choices;unordered_map<W,int,Hash> fail;U nodes,limit;
// -1 unknown, 0 impossible, 1 feasible. Unknown propagates immediately and is never cached.
int dfs(W u,int b){if(++nodes>limit)return -1;if(!u)return 1;if(!b)return 0;auto it=fail.find(u);if(it!=fail.end()&&it->second>=b)return 0;int hist[129]={};for(W m:opts)++hist[pc(m&u)];int gain=0,left=b;for(int i=128;i>0&&left;i--){int n=min(left,hist[i]);gain+=n*i;left-=n;}if(gain<pc(u)){fail[u]=max(fail[u],b);return 0;}W rem=u;int n=0;while(rem){int j=-1,m=129;for(int i=0;i<(int)coexist.size();i++)if(rem>>i&1){int x=pc(coexist[i]&rem);if(x<m){m=x;j=i;}}assert(j>=0);rem&=~coexist[j];if(++n>b){fail[u]=max(fail[u],b);return 0;}}int j=-1;for(int i=0;i<(int)choices.size();i++)if(u>>i&1&&(j<0||choices[i].size()<choices[j].size()))j=i;vector<W> q;for(W m:choices[j])q.push_back(m&u);sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());vector<W> best;for(W m:q){bool dom=false;for(W k:q)if(k!=m&&(m&k)==m){dom=true;break;}if(!dom)best.push_back(m);}sort(best.begin(),best.end(),[](W a,W c){return pc(a)>pc(c);});for(W m:best){int z=dfs(u&~m,b-1);if(z!=0)return z;}fail[u]=max(fail[u],b);return 0;}
U C[53][10], Ct[10][53];
template<int N> inline U rankFixed(U x){U r=0;for(int j=1;j<=N;++j){int i=__builtin_ctzll(x);x&=x-1;r+=Ct[j][i];}return r;}
struct OrbitResult{U seed,n;};
int main(int argc,char**argv){assert(argc==4);int budget=stoi(argv[1]);limit=stoull(argv[2]);vector<V> pts;vector<int> pg,ex,fs;vector<U> fm;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);for(int m=0;m<8192;m++){if(pc(m)==3){vector<V> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);(mod(det(q[0],q[1],q[2]))?ex:pg).push_back(m);}if(pc(m)==5)fs.push_back(m);}assert(pg.size()==52&&ex.size()==234&&fs.size()==1287);for(int f:fs){U m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);fm.push_back(m);}vector<array<int,52>> maps;for(V a:pts)for(V b:pts)for(V c:pts)if(mod(det(a,b,c)))for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){array<int,13> perm{};int used=0;for(int i=0;i<13;i++){V q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int &x:q)x=mod(x*v);auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();used|=1<<perm[i];}assert(pc(used)==13);array<int,52> g{};U seen=0;for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();seen|=1ull<<g[i];}assert(pc(seen)==52);maps.push_back(g);}assert(maps.size()==5616);

for(int i=0;i<=52;i++){C[i][0]=1;for(int j=1;j<=min(i,9);j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
assert(C[52][6]==20358520);
for(int i=0;i<=52;i++)for(int j=0;j<=9;j++)Ct[j][i]=C[i][j];
// mark all distinct images by direct combinadic addressing. Duplicate images within
// one orbit arise from its stabilizer; distinct group orbits are disjoint.
auto mark8=[&](U d,vector<bool>& bits){assert(!bits[rankFixed<8>(d)]);U n=0,m=d;int idx[8],k=0;for(U x=d;x;x&=x-1)idx[k++]=__builtin_ctzll(x);assert(k==8);for(auto &g:maps){U y=0;for(int i=0;i<8;i++)y|=1ull<<g[idx[i]];U r=rankFixed<8>(y);if(!bits[r]){bits[r]=true;++n;m=min(m,y);}}return OrbitResult{m,n};};
auto mark9=[&](U d,vector<bool>& bits){assert(!bits[rankFixed<9>(d)]);U n=0,m=d;int idx[9],k=0;for(U x=d;x;x&=x-1)idx[k++]=__builtin_ctzll(x);assert(k==9);for(auto &g:maps){U y=0;for(int i=0;i<9;i++)y|=1ull<<g[idx[i]];U r=rankFixed<9>(y);if(!bits[r]){bits[r]=true;++n;m=min(m,y);}}return OrbitResult{m,n};};
vector<bool> prev(C[52][8]), seen(C[52][9]);vector<U> reps;U prevLabels=0,prevFeasible=0,prevUnknown=0;
ifstream in(argv[3]);assert(in);string line;while(getline(in,line)){if(line.rfind("seed=",0)!=0)continue;unsigned long long d,n,nn;int rows,status;assert(sscanf(line.c_str(),"seed=%llu orbit=%llu rows=%d status=%d nodes=%llu",&d,&n,&rows,&status,&nn)==5);assert(pc(d)==8&&(status==1||status==-1));auto orb=mark8(d,prev);assert(orb.seed==d&&orb.n==n);reps.push_back(d);prevLabels+=n;(status==1?prevFeasible:prevUnknown)++;}
assert(reps.size()==123429&&prevLabels==673275096);
U sumNodes=0,wide=0;auto screen=[&](U d)->int{
vector<int> rows;for(int i=0;i<1287;i++)if(!(fm[i]&~d))rows.push_back(fs[i]);if(rows.size()>=128){++wide;return -1;}vector<W> raw;for(int e:ex){W m=0;for(int j=0;j<(int)rows.size();j++)if((e&rows[j])==e)m|=W(1)<<j;if(m)raw.push_back(m);}sort(raw.begin(),raw.end());raw.erase(unique(raw.begin(),raw.end()),raw.end());opts.clear();for(W m:raw){bool dom=false;for(W k:raw)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)opts.push_back(m);}choices.assign(rows.size(),{});coexist.assign(rows.size(),0);for(int j=0;j<(int)rows.size();j++)coexist[j]=W(1)<<j;for(W m:opts)for(int j=0;j<(int)rows.size();j++)if(m>>j&1){choices[j].push_back(m);coexist[j]|=m;}nodes=0;fail.clear();int result=dfs((W(1)<<rows.size())-1,budget); sumNodes+=nodes; return result;
};
U attempts=0,already=0,rejected=0,classes=0,labels=0,excluded=0,feasible=0,unknown=0,exlabels=0,flabels=0,ulabels=0,maxRows=0;
for(U d:reps)for(int i=0;i<52;i++)if(!(d>>i&1)){
 U e=d|(1ull<<i);++attempts;if(seen[rankFixed<9>(e)]){++already;continue;}
 bool ok=true;for(U z=e;z;z&=z-1)if(!prev[rankFixed<8>(e^(z&-z))]){ok=false;break;}if(!ok){++rejected;continue;}
 auto orb=mark9(e,seen);
 ++classes;labels+=orb.n;U seed=orb.seed;int nr=0;for(U m:fm)if(!(m&~seed))++nr;maxRows=max(maxRows,U(nr));
 nodes=0;int status=limit?screen(seed):-1;
 if(status==0){++excluded;exlabels+=orb.n;}else{if(status==1){++feasible;flabels+=orb.n;}else{++unknown;ulabels+=orb.n;}cout<<"seed="<<seed<<" orbit="<<orb.n<<" rows="<<nr<<" status="<<status<<" nodes="<<nodes<<'\n';}
}
assert(attempts==already+rejected+classes&&classes==excluded+feasible+unknown&&labels==exlabels+flabels+ulabels);
cout<<"size=9 budget="<<budget<<" limit="<<limit<<" predecessor_classes="<<reps.size()<<" predecessor_labelled="<<prevLabels<<" classes="<<classes<<" labelled="<<labels<<" attempts="<<attempts<<" already="<<already<<" rejected="<<rejected<<" excluded="<<excluded<<" feasible="<<feasible<<" unknown="<<unknown<<" exlabels="<<exlabels<<" flabels="<<flabels<<" ulabels="<<ulabels<<" nodes="<<sumNodes<<" max_rows="<<maxRows<<" wide_unknown="<<wide<<endl;
}
