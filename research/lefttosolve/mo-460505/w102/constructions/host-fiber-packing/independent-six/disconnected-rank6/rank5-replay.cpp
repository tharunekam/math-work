#include <cstdint>
#define main rank6_main
#include "rank6-replay.cpp"
#undef main
#include <unordered_map>
struct Ternary {uint32_t a=0,b=0;};
Ternary operator+(Ternary x,Ternary y){uint32_t x0=~(x.a|x.b),y0=~(y.a|y.b);return {(x0&y.a)|(x.a&y0)|(x.b&y.b),(x0&y.b)|(x.b&y0)|(x.a&y.a)};}
Ternary neg(Ternary x){return {x.b,x.a};}
uint64_t key(Ternary x){return (uint64_t(x.a)<<28)|x.b;}
Ternary encode(const Mat&g){Ternary t;int k=0;for(int i=0;i<7;i++)for(int j=i;j<7;j++,k++){if(g[i][j]==1)t.a|=1u<<k;else if(g[i][j]==2)t.b|=1u<<k;}return t;}
void run5(int p,const Model&m,const Mat&G){int det=0,found=0;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){vector<int> keep;for(int i=0;i<7;i++)if(i!=a&&i!=b)keep.push_back(i);Mat Q(5,vector<int>(5));for(int i=0;i<5;i++)for(int j=0;j<5;j++)Q[i][j]=G[keep[i]][keep[j]];int d;if(rankdet(Q,d)==5){assert(d==1);det=d;++found;}}assert(found&&det==1);
 vector<int> fs;for(int x:P){bool ok=true;for(int i=0;i<7;i++){int s=0;for(int j=0;j<7;j++)s+=G[i][j]*v[x][j];if(s%3)ok=false;}if(ok)fs.push_back(x);}assert(fs.size()==4);
 vector<int>C;for(int y:P)if(all_of(fs.begin(),fs.end(),[&](int f){return dot(v[y],v[f])==0;})&&individual(y,m))C.push_back(y);int n=C.size();assert(n<64);vector<uint64_t> good(n);vector<Ternary> O(n);
 for(int i=0;i<n;i++){B z;z[C[i]]=1;O[i]=encode(gram(z));for(int j=0;j<i;j++)if(pairgood(C[i],C[j],m)){good[i]|=1ull<<j;good[j]|=1ull<<i;}}
 unordered_map<uint64_t,vector<uint64_t>> triples;long long count3=0,count4=0,rawmatch=0,disjoint=0,compatible=0;set<uint64_t> completions;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(good[i]>>j&1)for(int k=j+1;k<n;k++)if((good[i]&good[j])>>k&1){++count3;triples[key(O[i]+O[j]+O[k])].push_back((1ull<<i)|(1ull<<j)|(1ull<<k));}
 Ternary target=encode(G);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(good[i]>>j&1)for(int k=j+1;k<n;k++)if((good[i]&good[j])>>k&1)for(int l=k+1;l<n;l++)if((good[i]&good[j]&good[k])>>l&1){++count4;auto it=triples.find(key(target+neg(O[i]+O[j]+O[k]+O[l])));if(it==triples.end())continue;uint64_t Q=(1ull<<i)|(1ull<<j)|(1ull<<k)|(1ull<<l),common=good[i]&good[j]&good[k]&good[l];for(auto T:it->second){++rawmatch;if(T&Q)continue;++disjoint;if(T&~common)continue;++compatible;B Y;for(int z=0;z<n;z++)if((T|Q)>>z&1)Y[C[z]]=1;assert(Y.count()==7&&gram(Y)==G);completions.insert(T|Q);}}
 cout<<"R5 "<<p<<" "<<det<<" "<<n<<" "<<count3<<" "<<count4<<" "<<rawmatch<<" "<<disjoint<<" "<<compatible<<" "<<completions.size()<<"\n";
}
int main(){for(int i=0;i<N;++i){int x=i;for(int j=0;j<7;++j){v[i][j]=x%3;x/=3;}}for(int a=0;a<N;++a)for(int b=0;b<N;++b){int x=0,p=1;for(int j=0;j<7;++j){x+=p*((v[a][j]+v[b][j])%3);p*=3;}ad[a][b]=x;if(!x)ng[a]=b;}for(int i=1;i<N;++i){pr[i]=min(i,ng[i]);if(pr[i]==i)P.push_back(i);}for(int a=0;a<6;++a)for(int b=a+1;b<6;++b){lab[a][b]=lab[b][a]=E.size();E.emplace_back(a,b);}for(int i=0;i<15;++i)for(int j=i+1;j<15;++j)for(int k=j+1;k<15;++k){set<int>s;for(int e:{i,j,k}){s.insert(E[e].first);s.insert(E[e].second);}if(s.size()==6)M.push_back({i,j,k});}assert(M.size()==15);
 map<int,int>L={{0,729},{1,733},{9,1003},{12,1009},{5,1063},{3,1053}};Model base;assert(build(L,base));int count[8]={};for(int p:P){if(base.F[p]||base.own[p]||base.all[p])continue;bool ok=true;for(int x:pts(base.F))if((secb(x,p)&base.F).any()){ok=false;break;}if(!ok)continue;L[7]=p;Model m;if(build(L,m)){Mat G=gram(m.K);int det,r=rankdet(G,det);++count[r];if(r==7)assert(det==2);if(r==5)run5(p,m,G);}L.erase(7);}cout<<"RANKS "<<count[5]<<" "<<count[6]<<" "<<count[7]<<"\n";}
