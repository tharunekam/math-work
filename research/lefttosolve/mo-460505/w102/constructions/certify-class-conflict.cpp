// Generate an independently checkable obstruction by gluing explicit triangles
// whenever two forced closures contain a common noncollinear triple.
#include "check-plane-classes.cpp"
#include <set>
struct Embedding {int index, off;};
int main(int argc,char**argv){
 int a=29,b=162,shortGoal=0;if(argc==3){if(string(argv[1])=="--short")shortGoal=stoi(argv[2]);else{a=stoi(argv[1]);b=stoi(argv[2]);}}
 init();short D[n];fill(D,D+n,-1);int h,k;while(cin>>h>>k)D[h]=k;
 vector<int> avail;for(int i=1;i<n;++i)if(D[i]>=0)avail.push_back(i);
 vector<vector<int>> hulls;unordered_map<int,vector<Embedding>> rev;
 set<int> used;int marks[n]{},stamp=0;
 for(int x:avail)for(int y:avail)if(x<y&&nonlinear(D,0,x,y)){
  auto [key,off]=normal(0,x,y);if(!used.insert(key).second)continue;
  vector<int>X={0,key/n,key%n};++stamp;for(int p:X)marks[p]=stamp;
  for(size_t i=0;i<X.size();++i)for(size_t j=0;j<i;++j){
   int d=D[sub[X[i]][X[j]]];if(d<0)continue;int z=sub[d][add[X[i]][X[j]]];
   if(marks[z]!=stamp){marks[z]=stamp;X.push_back(z);}
  }
  if(X.size()==3)continue;int ix=hulls.size();hulls.push_back(X);
  for(size_t i=0;i<X.size();++i)for(size_t j=0;j<i;++j)for(size_t k=0;k<j;++k){
    if(!nonlinear(D,X[i],X[j],X[k]))continue;
    auto [q,anchor]=normal(X[i],X[j],X[k]);rev[q].push_back({ix,anchor});
    if(!add[add[X[i]][X[j]]][X[k]])for(int v:{X[i],X[j],X[k]})if(v!=anchor)rev[q].push_back({ix,v});
  }
 }
 auto success=[&](const vector<int>&P){
  if(!shortGoal)return P.size()>=28;
  bool full=false;for(int x:P)if(marks[add[x][shortGoal]]==stamp&&marks[sub[x][shortGoal]]==stamp){full=true;break;}
  return full&&HostRequirements::span(P).size()>27;
 };
 auto solve=[&](int a,int b){
  vector<int>P={0,a,b};++stamp;marks[0]=marks[a]=marks[b]=stamp;vector<array<int,6>> proof;
  for(size_t i=0;i<P.size()&&!success(P);++i)for(size_t j=0;j<i&&!success(P);++j)for(size_t k=0;k<j&&!success(P);++k){
   int x=P[k],y=P[j],z=P[i];if(!nonlinear(D,x,y,z))continue;
   auto [q,anchor]=normal(x,y,z);auto it=rev.find(q);if(it==rev.end())continue;
   for(auto [ix,off]:it->second){
    int t=sub[anchor][off];auto& X=hulls[ix];size_t prev=P.size();
    for(int p:X){int v=add[p][t];if(marks[v]!=stamp){marks[v]=stamp;P.push_back(v);}}
    if(P.size()>prev)proof.push_back({x,y,z,t,add[t][X[1]],add[t][X[2]]});
    if(success(P))break;
   }
  }
  if(!success(P))return false;
  cout<<"{\"short_goal\":"<<shortGoal<<",\"seed\":[0,"<<a<<','<<b<<"],\"steps\":[";
  bool first=true;for(auto row:proof){if(!first)cout<<',';first=false;cout<<'[';
   for(int k=0;k<6;++k){if(k)cout<<',';cout<<row[k];}cout<<']';}
  cout<<"],\"mandatory_size\":"<<P.size()<<"}\n";return true;
 };
 if(shortGoal){
  for(const auto& X:hulls){++stamp;for(int x:X)marks[x]=stamp;if(success(X)&&solve(X[1],X[2]))return 0;}
 }
 if(solve(a,b))return 0;
 for(int x:avail)for(int y:avail)if(x<y&&nonlinear(D,0,x,y)&&solve(x,y))return 0;
 return 1;
}
