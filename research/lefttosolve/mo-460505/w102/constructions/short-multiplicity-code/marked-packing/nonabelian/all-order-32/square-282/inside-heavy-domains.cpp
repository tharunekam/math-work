#define main original_main
#include "double-host-layouts.cpp"
#undef main
#include <map>
#include <sstream>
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
int main(int argc,char**argv){
 if(argc!=5)return 2;ifstream data(argv[1]),boards(argv[2]),piv(argv[3]);ofstream out(argv[4]);
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)add[a][b]=(a%3+b%3)%3+3*add[a/3][b/3];
 for(int a=0;a<N;a++){opp[a]=add[a][a];ray[a]=min(a,opp[a]);}
 vector<Board>bases;int id;while(data>>id){Board b(id,out);for(int &v:b.x){data>>v;v=ray[v];}for(int&v:b.H)data>>v;b.setup();bases.push_back(move(b));}
 string line;vector<string>rows;while(getline(boards,line))rows.push_back(line);
 int board,z;while(piv>>board>>id>>z){auto&B=bases[id];Fill F{B,{},{},board,out};F.pivot=z;
  istringstream s(rows[board]);int old,orb;s>>old>>orb;if(orb!=id)abort();int m,y;
  while(s>>m>>y){auto it=find_if(B.options.begin(),B.options.end(),[&](const Block&q){return q.labels==m;});
    F.hosts.push_back(*it);F.extra.push_back(y);}
  F.finish();if(!F.passes)abort();
  vector<int>options;for(int x=1;x<N;x++)if(ray[x]==x){F.additional={x};F.passes=0;F.finish();if(F.passes)options.push_back(x);}
  out<<board<<' '<<id<<' '<<z;for(int x:options)out<<' '<<x;out<<'\n';
 }
}
