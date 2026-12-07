#define main original_main
#include "double-host-layouts.cpp"
#undef main
#include <map>
#include <sstream>
struct Section{
  const Board& b;int src,t;ofstream&out;vector<Set>marks,spaces;vector<int>K;
  vector<int>domain;uint64_t nodes=0,leaves=0,solutions=0;
  bool permitted(int v)const{
    for(auto&P:spaces)if(P[v])return false;
    for(size_t i=0;i<K.size();i++){if(K[i]==v)return false;for(size_t j=0;j<i;j++)if(v==sec(K[i],K[j])||v==sec(K[i],opp[K[j]]))return false;}return true;
  }
  bool low(const array<int,4>&omit){
    vector<int> lo(K.size()),hi(K.size());Set used;
    for(size_t i=0;i<marks.size();i++)used|=spaces[i]&~marks[i];
    for(int h=0;h<4;h++)for(int j=0;j<int(K.size());j++){
      int u=K[j],a=b.x[b.H[h]];bool inside=false;
      for(const auto &Q:marks)if(Q[a]&&Q[u])inside=true;
      if(a==u||omit[h]==j||inside)continue;
      used[sec(a,u)]=used[sec(a,opp[u])]=1;
    }
    int sumHigh=0;for(int j=0;j<int(K.size());j++){
     if(j<15&&find(b.H.begin(),b.H.end(),j)!=b.H.end())continue;
     int internal=0,seen=0,single=0;
     for(auto&Q:marks)if(Q[K[j]]){internal++;for(int h=0;h<4;h++)if(Q[b.x[b.H[h]]])seen|=1<<h;}
     for(int h=0;h<4;h++)if(!(seen>>h&1)&&omit[h]!=j)single++;
     int weight=j<15?1:3;hi[j]=3*weight-internal-single;if(hi[j]<0)return false;
     lo[j]=max(0,2*single+3*hi[j]-(23-t));if(lo[j]>hi[j])return false;sumHigh+=hi[j];
    }
    struct LowEdge{int a,b,q,r;};vector<LowEdge>e;vector<int>deg(K.size());
    for(int a=0;a<int(K.size());a++)for(int c=a+1;c<int(K.size());c++){
     if(!hi[a]||!hi[c])continue;
     bool paired=false;for(auto&Q:marks)if(Q[K[a]]&&Q[K[c]])paired=true;if(paired)continue;
     int q=sec(K[a],K[c]),r=sec(K[a],opp[K[c]]);if(used[q]||used[r])continue;
     e.push_back({a,c,q,r});deg[a]++;deg[c]++;
    }
    if(int(e.size())<sumHigh-30)return false;
    for(int j=0;j<int(K.size());j++)if(deg[j]<lo[j])return false;
    auto select=[&](auto&&self,vector<LowEdge> edges,int n)->bool{
     vector<int>available(K.size());for(auto&v:edges){available[v.a]++;available[v.b]++;}
     int j=-1,mn=500;for(int i=0;i<int(K.size());i++)if(lo[i]>0){
      if(available[i]<lo[i])return false;
      if(available[i]-lo[i]<mn){mn=available[i]-lo[i];j=i;}}
     if(j<0&&n>=sumHigh-30)return true;
     if(n+int(edges.size())<sumHigh-30)return false;
     for(int i=0;i<int(edges.size());i++){
      auto v=edges[i];if(j>=0&&v.a!=j&&v.b!=j)continue;
      --lo[v.a];--lo[v.b];--hi[v.a];--hi[v.b];vector<LowEdge> next;
      for(int k=0;k<int(edges.size());k++)if(k!=i){auto u=edges[k];
       if(!hi[u.a]||!hi[u.b]||u.q==v.q||u.q==v.r||u.r==v.q||u.r==v.r)continue;
       if(k<i&&(j<0||u.a==j||u.b==j))continue;next.push_back(u);}
      bool ok=self(self,move(next),n+1);++lo[v.a];++lo[v.b];++hi[v.a];++hi[v.b];if(ok)return true;
     }return false;
    };return select(select,e,0);
  }
  bool evaluate(bool final){
    struct Edge{int a,u,j,v;};vector<Edge>clause;
    vector<array<int,2>>lines[4];vector<int>labels[4];array<int,4> forced{-1,-1,-1,-1};
    for(int a=0;a<4;a++)for(int u=0;u<int(K.size());u++){
      int h=b.x[b.H[a]],v=K[u];if(v==h)continue;
      bool known=false;for(const auto &Q:marks)if(Q[h]&&Q[v])known=true;if(known)continue;
      auto e=array<int,2>{sec(h,v),sec(h,opp[v])};
      for(auto&P:spaces)if(P[e[0]]||P[e[1]]){
        if(forced[a]>=0&&forced[a]!=u)return false;forced[a]=u;break;}
      lines[a].push_back(e);labels[a].push_back(u);
    }
    for(int a=0;a<4;a++)for(int j=a+1;j<4;j++)for(size_t l=0;l<lines[a].size();l++)for(size_t k=0;k<lines[j].size();k++){
      auto A=lines[a][l],B=lines[j][k];if(A[0]==B[0]||A[0]==B[1]||A[1]==B[0]||A[1]==B[1])clause.push_back({a,labels[a][l],j,labels[j][k]});
    }
    auto solve=[&](auto&&self,array<int,4> omit)->bool{
      for(auto c:clause){if(omit[c.a]==c.u||omit[c.j]==c.v)continue;
       if(omit[c.a]<0){auto s=omit;s[c.a]=c.u;if(self(self,s))return true;}
       if(omit[c.j]<0){omit[c.j]=c.v;return self(self,omit);}return false;}
      for(int i=0;i<15;i++)if(find(b.H.begin(),b.H.end(),i)==b.H.end()){
       int hosts=0,m=0;for(auto&Q:marks)if(Q[K[i]]){hosts++;for(int a=0;a<4;a++)if(Q[b.x[b.H[a]]])m|=1<<a;}
       int remaining=0;for(int a=0;a<4;a++)if(!(m>>a&1)&&omit[a]!=i)remaining|=1<<a;
       if(hosts+bits(remaining)>3){
        for(int a=0;a<4;a++)if((remaining>>a&1)&&omit[a]<0){auto s=omit;s[a]=i;if(self(self,s))return true;}return false;}
      }
      if(final){
       for(int h=0;h<4;h++)if(omit[h]<0){
        for(int u:labels[h]){auto ss=omit;ss[h]=u;if(self(self,ss))return true;}return false;}
       return low(omit);
      }return true;
    };
    if(!solve(solve,forced))return false;
    if(final){solutions++;out<<src<<' '<<b.id<<' '<<t;
     for(int v:K)out<<' '<<v;for(auto&Q:marks)for(size_t u=Q._Find_first();u<N;u=Q._Find_next(u))out<<' '<<u;out<<'\n';}
    return true;
  }
  void choose(size_t first){
    nodes++;if(K.size()==size_t(15+t)){leaves++;evaluate(true);return;}
    for(size_t j=first;j<domain.size();j++)if(permitted(domain[j])){
      K.push_back(domain[j]);if(evaluate(false))choose(j+1);K.pop_back();}
  }
  void complete(size_t index){
    while(index<marks.size()&&marks[index].count()==4)index++;
    if(index==marks.size()){run();return;}
    vector<int> pair;for(size_t u=marks[index]._Find_first();u<N;u=marks[index]._Find_next(u))pair.push_back(u);
    if(pair.size()!=2)abort();
    Set oldp=spaces[index],oldq=marks[index];int a=pair[0],c=pair[1];
    for(int v=1;v<N;v++)if(ray[v]==v&&v!=a&&v!=c){
      for(int p:{a,opp[a]})for(int q:{c,opp[c]}){
       int w=ray[add[add[p][q]][v]];if(w<=v||w==a||w==c)continue;
       Set Q;for(int y:{v,w,a,c})Q[y]=true;Set P=Q;
       for(int A:{v,w,a,c})for(int B:{v,w,a,c})if(A<B){P[sec(A,B)]=P[sec(A,opp[B])]=1;}
       if(P.count()!=13)continue;
       bool ok=true;for(int y:K)if(P[y]&&!Q[y])ok=false;
       for(size_t h=0;h<marks.size();h++)if(h!=index){
        Set joint=P&spaces[h];if(joint.count()>1||(joint&~(Q&marks[h])).any())ok=false;}
       if(!ok)continue;size_t n=K.size();
       for(int y:{v,w})if(find(K.begin(),K.end(),y)==K.end()){
        for(size_t i=0;i<K.size();i++)for(size_t j=0;j<i;j++)if(y==sec(K[i],K[j])||y==sec(K[i],opp[K[j]]))ok=false;
        K.push_back(y);}
       if(K.size()<=size_t(15+t)&&ok){spaces[index]=P;marks[index]=Q;complete(index+1);spaces[index]=oldp;marks[index]=oldq;}
       K.resize(n);
      }}
  }
  void run(){
    domain.clear();
    if(K.size()>size_t(15+t))return; if(K.size()==size_t(15+t)){leaves++;evaluate(true);return;} if(!evaluate(false))return;
    for(int v=1;v<N;v++)if(v==ray[v]&&permitted(v)){K.push_back(v);bool ok=evaluate(false);K.pop_back();if(ok)domain.push_back(v);}
    choose(0);
  }
};
int main(int argc,char**argv){
 if(argc!=8)return 2;ifstream queue(argv[7]);vector<bool>pick(4458);int item;while(queue>>item){if(item<0||item>=4458||pick[item])abort();pick[item]=true;} int begin=stoi(argv[4]),end=stoi(argv[5]);ofstream receipt(argv[6]);ifstream f(argv[1]),inp(argv[2]);ofstream out(argv[3]);
 for(int a=0;a<N;a++)for(int c=0;c<N;c++)add[a][c]=(a%3+c%3)%3+3*add[a/3][c/3];
 for(int a=0;a<N;a++){opp[a]=add[a][a];ray[a]=min(a,opp[a]);}
 vector<Board>bases;int id;while(f>>id){Board B(id,out);for(int&v:B.x){f>>v;v=ray[v];}for(int&v:B.H)f>>v;B.setup();bases.push_back(move(B));}
 string line;int src=0;uint64_t final=0,nd=0,leaves=0;int cnt3=0,cnt5=0;
 while(getline(inp,line)){if(src>=end)break;if(src<begin||!pick.at(src)){src++;continue;}istringstream s(line);int prior;s>>prior>>id;const auto&B=bases[id];
  vector<int>labs,extr;int m,y;while(s>>m>>y){labs.push_back(m);extr.push_back(y);}
  int count=0;for(int u:labs)count+=bits(u)==2;
  
  int t=5;Section S{B,src++,t,out};
  S.K.assign(B.x.begin(),B.x.end());
  for(size_t i=0;i<labs.size();i++){
   int a=labs[i];
   auto it=find_if(B.options.begin(),B.options.end(),[&](const Block&q){return q.labels==a;});
   Set q;for(int j=0;j<15;j++)if(a>>j&1)q[B.x[j]]=true;if(extr[i]){q[extr[i]]=true;if(find(S.K.begin(),S.K.end(),extr[i])==S.K.end())S.K.push_back(extr[i]);}
   S.marks.push_back(q);S.spaces.push_back(it->P);
  }
  if(t==3){
   bool ok=true;for(int a=0;a<4;a++){int n=0;for(int q:labs)n+=bits(q)==2&&bool(q>>B.H[a]&1);if(n!=1)ok=false;}if(!ok)continue;
   cnt3++;}else cnt5++;
  S.complete(0);out.flush();receipt<<S.src<<' '<<S.nodes<<' '<<S.leaves<<' '<<S.solutions<<' '<<out.tellp()<<std::endl;nd+=S.nodes;final+=S.solutions;leaves+=S.leaves;
 }
 cout<<cnt3<<' '<<cnt5<<' '<<nd<<' '<<leaves<<' '<<final<<'\n';
}
