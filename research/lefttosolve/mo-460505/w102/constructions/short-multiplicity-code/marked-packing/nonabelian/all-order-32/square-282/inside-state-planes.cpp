#define main original_main
#include "double-host-layouts.cpp"
#undef main
#include <map>
#include <sstream>
ofstream states;
struct Fill{
 Board&b;vector<Block>hosts;vector<int> extra;int src;ofstream &out;
 uint64_t tries=0,passes=0;int pivot=0;vector<int> additional;
 void finish(){
  tries++;vector<int>K(b.x.begin(),b.x.end());for(int p:extra)if(p&&find(K.begin(),K.end(),p)==K.end())K.push_back(p);
  for(int q:additional){if(find(K.begin(),K.end(),q)!=K.end())return;K.push_back(q);} Set M;for(int v:K)M[v]=true;
  for(size_t i=0;i<K.size();i++)for(size_t j=0;j<i;j++)if(M[sec(K[i],K[j])]||M[sec(K[i],opp[K[j]])])return;
  array<int,4>miss{},must{};array<array<int,4>,4>shared;for(auto&r:shared)r.fill(-1);
  vector<Set>actual;Set ordinary;
  for(size_t t=0;t<hosts.size();t++){
   auto&P=hosts[t];Set a;for(int i=0;i<15;i++)if(P.labels>>i&1)a[b.x[i]]=true;if(extra[t])a[extra[t]]=true;
   if((P.P&M)!=a || (ordinary&P.P).any())return;
   for(int h=0;h<4;h++)if(P.centers>>h&1)for(int j=h+1;j<4;j++)if(P.centers>>j&1)shared[h][j]=shared[j][h]=t;
   ordinary|=(P.P&~a);actual.push_back(a);
  }
  // Edges incident to two maxima must have symmetric miss status.
  for(int h=0;h<4;h++)for(int j=0;j<4;j++)if(h!=j){if(shared[h][j]<0)miss[h]|=1<<b.H[j];else must[h]|=1<<b.H[j];}
  for(int h=0;h<4;h++){
   must[h]|=1<<b.H[h];
   for(size_t u=0;u<K.size();u++)if(int(u)!=b.H[h]){
    int a=sec(b.x[b.H[h]],K[u]),d=sec(b.x[b.H[h]],opp[K[u]]);
    for(size_t t=0;t<hosts.size();t++){
     auto&P=hosts[t];bool center=P.centers>>h&1, inside=actual[t][K[u]];
     if(center&&inside){must[h]|=1<<u;continue;}
     if(P.P[a]||P.P[d])miss[h]|=1<<u;
    }
   }
   if(bits(miss[h])>1 || (miss[h]&must[h]))return;
  }
  struct Edge{int h,u,j,v;};vector<Edge> clauses;
  for(int h=0;h<4;h++)for(int j=h+1;j<4;j++)for(int u=0;u<int(K.size());u++)if(u!=b.H[h])
   for(int v=0;v<int(K.size());v++)if(v!=b.H[j]){
    if(u==b.H[j]&&v==b.H[h])continue;
    int a=sec(K[b.H[h]],K[u]),c=sec(K[b.H[h]],opp[K[u]]);
    int d=sec(K[b.H[j]],K[v]),e=sec(K[b.H[j]],opp[K[v]]);
    if(a!=d&&a!=e&&c!=d&&c!=e)continue;
    int t=shared[h][j];
    if(t>=0){
     const auto&P=hosts[t];
     bool first=actual[t][K[u]]||(bits(P.labels)==2&&u>=15);
     bool second=actual[t][K[v]]||(bits(P.labels)==2&&v>=15);
     if(first&&second)continue;
    }
    clauses.push_back({h,u,j,v});
   }
  auto assign=[&](array<int,4>&m,int h,int u){
   m[h]|=1<<u;if(bits(m[h])>1 || (m[h]&must[h]))return false;
   for(int j=0;j<4;j++)if(u==b.H[j]){m[j]|=1<<b.H[h];if(bits(m[j])>1||(m[j]&must[j]))return false;}
   return true;
  };
  auto solve=[&](auto&& self,array<int,4> now)->bool{
   for(auto q:clauses){
    if(((now[q.h]>>q.u)|(now[q.j]>>q.v))&1)continue;
    auto a=now;if(assign(a,q.h,q.u)&&self(self,a))return true;
    a=now;return assign(a,q.j,q.v)&&self(self,a);
   }
   for(int u=0;u<15;u++)if(find(b.H.begin(),b.H.end(),u)==b.H.end()){
    int used=0,paired=0;for(auto&P:hosts)if(P.labels>>u&1){used++;paired|=P.centers;}
    int next=0;for(int h=0;h<4;h++)if(!(paired>>h&1)&&!(now[h]>>u&1))next|=1<<h;
    if(used+bits(next)>3){
     for(int h=0;h<4;h++)if(next>>h&1){auto a=now;if(assign(a,h,u)&&self(self,a))return true;}return false;}
   }
   return true;
  };
  for(int z=pivot;z==pivot;z++)if(z==ray[z]&&!M[z]&&!ordinary[z]){
   Set protectedShort,lines;bool ok=true;
   for(int p:K)for(int t:{sec(z,p),sec(z,opp[p])}){lines[t]=true;if(ordinary[t]||M[t])ok=false;}
   if(!ok)continue;
   auto now=miss;
   for(int h=0;h<4&&ok;h++)for(int u=0;u<int(K.size())&&ok;u++)if(u!=b.H[h]){
    int a=sec(K[b.H[h]],K[u]),d=sec(K[b.H[h]],opp[K[u]]);
    if(a==z||d==z||lines[a]||lines[d])if(!assign(now,h,u))ok=false;
   }
   if(ok&&solve(solve,now))passes++;
  }
 }
};
int required_hosts(const Fill&F,int z,vector<int>K,int initial_min,vector<int>&counts){
 Set o,taken;int t=K.size()-15;for(int v:K)taken[v]=1;
 int cap=0;for(size_t j=0;j<F.hosts.size();j++){Set q;for(int i=0;i<15;i++)if(F.hosts[j].labels>>i&1)q[F.b.x[i]]=1;if(F.extra[j])q[F.extra[j]]=1;o|=F.hosts[j].P&~q;}
 Set PZ;for(int v:K){PZ[sec(z,v)]=PZ[sec(z,opp[v])]=true;}
 vector<Set>quads,planes;vector<int>required;int n=K.size();array<int,N>idx;idx.fill(-1);for(int i=0;i<n;i++)idx[K[i]]=i;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int a:{K[i],opp[K[i]]})for(int b:{K[j],opp[K[j]]}){
  int w=ray[add[add[a][b]][K[k]]];if(idx[w]<=k)continue;Set q;q[K[i]]=q[K[j]]=q[K[k]]=q[w]=1;Set p=q;
  for(size_t a=q._Find_first();a<N;a=q._Find_next(a))for(size_t c=q._Find_next(a);c<N;c=q._Find_next(c)){p[sec(a,c)]=p[sec(a,opp[c])]=true;}
  if(p.count()!=13||p[z]||(p&PZ).any()||(p&taken)!=q)continue;
  int centers=0,lab=0;for(int i=0;i<15;i++)if(q[K[i]])lab|=1<<i;for(int h:F.b.H)centers+=q[K[h]];
  bool ok=true,known=false;for(size_t j=0;j<F.hosts.size();j++){auto&B=F.hosts[j];Set common=p&B.P;
   if(centers>=2&&lab==B.labels){if(bits(lab)>=3&&F.extra[j]&&!q[F.extra[j]])ok=false;known|=bits(lab)>=3;continue;}
   if(common.count()>1)ok=false;else if(common.any()){size_t v=common._Find_first();if(!q[v]||(!taken[v]))ok=false;}}
  if(!ok)continue;
  if(known)required.push_back(quads.size());quads.push_back(q);planes.push_back(p);
 }
 Set all=o;for(int h:F.b.H)for(int v:K)if(K[h]!=v){all[sec(K[h],v)]=all[sec(K[h],opp[v])]=1;}
 auto projected=[&](const Set&x){Set y;for(size_t v=x._Find_first();v<N;v=x._Find_next(v))y[min(int(v),min(sec(z,v),sec(z,opp[v])))]=1;return int(y.count());};
 int lower=max(initial_min,projected(all)-8);if(lower>84)return false;
 int pmax=(84-lower)/3;int lower_n=t+5-pmax;if(int(quads.size())<lower_n)return false;
 for(int h:F.b.H){int available=0;for(auto&q:quads)available+=q[K[h]];if(available<(t+2)/2)return false;}
 for(int h=15;h<n;h++){int available=0;for(auto&q:quads)available+=q[K[h]];if(2*(9-available)>23-t)return false;}
 int prescribed=0;for(int q:required)prescribed|=1<<q;
 int ways=0,validplanes=0,missTrials=0;
 for(int sel=0;sel<(1<<quads.size());sel++){
  if((sel&prescribed)!=prescribed)continue;
  int pz=t+5-bits(sel);if(pz<0||pz>pmax)continue;
  Set own;vector<int>inc(n),partner(n);bool good=true;int doubleInside=0;
  for(int a=0;a<int(quads.size())&&good;a++)if(sel>>a&1){
   for(int b=0;b<a;b++)if(sel>>b&1){Set share=planes[a]&planes[b];if(share.count()>1||(share&~(quads[a]&quads[b])).any())good=false;}
   own|=(planes[a]&~quads[a]);
   int m=0,nh=0;for(int j=0;j<n;j++)if(quads[a][K[j]])m|=1<<j;for(int h:F.b.H)nh+=(m>>h)&1;
   if(nh>2)good=false;if(nh==2)doubleInside++;
   for(int j=0;j<n;j++)if(m>>j&1){inc[j]++;partner[j]|=m;}
  }
  for(int h:F.b.H)if(inc[h]<(t+2)/2)good=false;
  for(int j=15;j<n;j++)if(2*(9-inc[j])>23-t)good=false;
  if(!good)continue;
  validplanes++;array<vector<int>,4>options;
  for(int g=0;g<4&&good;g++){
   int h=F.b.H[g],must=-1;int free=0;
   for(int j=0;j<n;j++)if(j!=h&&!(partner[h]>>j&1)){
    int aa=sec(K[h],K[j]),cc=sec(K[h],opp[K[j]]);free|=1<<j;
    if(own[aa]||own[cc]||PZ[aa]||PZ[cc]||z==aa||z==cc){
      if(must>=0&&must!=j){good=false;break;}must=j;
    }}
   if(must>=0){if(find(F.b.H.begin(),F.b.H.end(),must)!=F.b.H.end()){good=false;break;}options[g].push_back(must);}
   else{options[g].push_back(-1);for(int j=0;j<n;j++)if((free>>j&1)&&find(F.b.H.begin(),F.b.H.end(),j)==F.b.H.end())options[g].push_back(j);}
  }
  if(!good)continue;
  int nonmaxexternal=72-bits(sel)-(48-(inc[F.b.H[0]]+inc[F.b.H[1]]+inc[F.b.H[2]]+inc[F.b.H[3]])-(6-doubleInside));
  for(int a:options[0])for(int b:options[1])for(int c:options[2])for(int d:options[3]){
   int miss[4]={a,b,c,d};Set occupied=own;vector<int>single(n);bool ok=true;
   for(int j=0;j<4&&ok;j++){int h=F.b.H[j],mates=0;
    for(int u=0;u<n;u++)if(u!=h&&!(partner[h]>>u&1)&&miss[j]!=u){mates++;single[u]++;
     auto it=find(F.b.H.begin(),F.b.H.end(),u);if(it!=F.b.H.end()&&it-F.b.H.begin()<j)continue;
     int q=sec(K[h],K[u]),r=sec(K[h],opp[K[u]]);
     if(occupied[q]||occupied[r]){ok=false;break;}occupied[q]=occupied[r]=1;
    }
    if(mates>12-inc[h])ok=false;
   }
   if(!ok||projected(occupied)>84-3*pz)continue;
   vector<int>lo(n),hi(n),deg(n);int total=0;
   for(int u=0;u<n;u++)if(find(F.b.H.begin(),F.b.H.end(),u)==F.b.H.end()){
    hi[u]=(u<15?3:9)-inc[u]-single[u];lo[u]=max(0,2*single[u]+3*hi[u]-(23-t));total+=hi[u];
    if(hi[u]<lo[u]){ok=false;break;}}
   if(!ok)continue;
   int possible=0;for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(hi[u]&&hi[v]&&!(partner[u]>>v&1)){
    int q=sec(K[u],K[v]),r=sec(K[u],opp[K[v]]);
    if(q==z||r==z||PZ[q]||PZ[r]||occupied[q]||occupied[r])continue;deg[u]++;deg[v]++;possible++;}
   if(possible<total-nonmaxexternal)continue;
   for(int u=0;u<n;u++)if(deg[u]<lo[u])ok=false;
   if(ok){missTrials++;ways++;
    states<<F.src<<' '<<F.b.id<<' '<<z<<' '<<n;
    for(int v:K)states<<' '<<v;
    for(int h:F.b.H)states<<' '<<h;
    states<<' '<<bits(sel);
    for(int a=0;a<int(quads.size());a++)if(sel>>a&1)for(int j=0;j<n;j++)if(quads[a][K[j]])states<<' '<<j;
    for(int m:miss)states<<' '<<m;
    states<<'\n';
   }
  }
 }
 if(!ways)return false;
 counts={int(quads.size()),int(required.size()),pmax,lower_n,validplanes,missTrials};return true;
}
int main(int argc,char**argv){
 if(argc!=7)return 2;states.open(argv[6]);ifstream data(argv[1]),boards(argv[2]),piv(argv[3]);ifstream dom(argv[4]);ofstream out(argv[5]);
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)add[a][b]=(a%3+b%3)%3+3*add[a/3][b/3];
 for(int a=0;a<N;a++){opp[a]=add[a][a];ray[a]=min(a,opp[a]);}
 vector<Board>bases;int id;while(data>>id){Board b(id,out);for(int &v:b.x){data>>v;v=ray[v];}for(int&v:b.H)data>>v;b.setup();bases.push_back(move(b));}
 string line;vector<string>rows;while(getline(boards,line))rows.push_back(line);
 int board,z;while(piv>>board>>id>>z){auto&B=bases[id];Fill F{B,{},{},board,out};F.pivot=z;
  istringstream s(rows[board]);int old,orb;s>>old>>orb;if(orb!=id)abort();int m,y;
  while(s>>m>>y){auto it=find_if(B.options.begin(),B.options.end(),[&](const Block&q){return q.labels==m;});
    F.hosts.push_back(*it);F.extra.push_back(y);}
  string dline;if(!getline(dom,dline))abort();istringstream dr(dline);int r1,r2,r3;dr>>r1>>r2>>r3;if(r1!=board||r2!=id||r3!=z)abort();
  vector<int>doms;int y1;while(dr>>y1)doms.push_back(y1);
  vector<int>fixed(B.x.begin(),B.x.end());for(int x:F.extra)if(x&&find(fixed.begin(),fixed.end(),x)==fixed.end())fixed.push_back(x);
  for(int mask=0;mask<(1<<doms.size());mask++){F.additional.clear();for(size_t j=0;j<doms.size();j++)if(mask>>j&1)F.additional.push_back(doms[j]);
   vector<int>K=fixed;K.insert(K.end(),F.additional.begin(),F.additional.end());int t=K.size()-15;
   if(t>9||t==8)continue;F.passes=0;F.finish();if(!F.passes)continue;vector<int>cs;
   if(required_hosts(F,z,K,0,cs)){out<<board<<' '<<id<<' '<<z<<' '<<t<<' '<<mask;for(int c:cs)out<<' '<<c;out<<'\n';}
  }
 }
}
