#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Point {int x,y;};
int norm(Point a,Point b){int x=a.x-b.x,y=a.y-b.y;return x*x+x*y+y*y;}
struct Need {array<int,16> a{};int n=0;bool has(int d)const{return find(a.begin(),a.begin()+n,d)!=a.begin()+n;}void add(int d){if(!has(d))a[n++]=d;}};
struct Option{int i;Need need;};
map<string,string> representatives;
long long totalnodes=0,totalcompletions=0;
bool emitAll=false;
string invariant(const vector<Point>& points,const vector<int>& picked){
  map<int,vector<int>> deg;
  for(int i=0;i<(int)picked.size();i++)for(int j=0;j<i;j++){
    int d=norm(points[picked[i]],points[picked[j]]);
    if(!deg.count(d))deg[d]=vector<int>(picked.size());
    ++deg[d][i];++deg[d][j];
  }
  vector<int> edges;vector<vector<pair<int,int>>> stars(picked.size());
  for(const auto&[d,ds]:deg){int e=0;for(int v:ds)e+=v;e/=2;edges.push_back(e);for(int i=0;i<(int)picked.size();i++)stars[i].push_back({e,ds[i]});}
  sort(edges.begin(),edges.end());for(auto&s:stars)sort(s.begin(),s.end());sort(stars.begin(),stars.end());
  ostringstream o;for(int x:edges)o<<x<<',';o<<';';for(auto&s:stars){for(auto[e,d]:s)o<<e<<':'<<d<<',';o<<';';}return o.str();
}
struct Search{
 int D,target,k;vector<Point> p;vector<vector<int>> d;vector<int> pick;vector<bool> known;long long nodes=0,hits=0;
 bool compatible(const Option&a,const Option&b,int slack)const{
  if(d[a.i][b.i]>D)return false;
  int n=a.need.n;for(int t=0;t<b.need.n;t++)if(!a.need.has(b.need.a[t]))++n;
  int x=d[a.i][b.i];if(!known[x]&&!a.need.has(x)&&!b.need.has(x))++n;return n<=slack;
 }
 bool bound(const vector<Option>&opts,int need,int slack)const{
  vector<vector<int>> bins;
  for(int i=0;i<(int)opts.size();i++){
   int j=0;for(;j<(int)bins.size();j++){bool independent=true;for(int h:bins[j])if(compatible(opts[i],opts[h],slack)){independent=false;break;}if(independent)break;}
   if(j==(int)bins.size()){bins.emplace_back();if((int)bins.size()>=need)return true;}bins[j].push_back(i);
  }return false;
 }
 void save(){
  ++hits;++totalcompletions;string key=invariant(p,pick);if(!emitAll&&representatives.count(key))return;
  ostringstream o;o<<"{\"D\":"<<D<<",\"points\":[";bool first=true;set<int>pal;
  for(int i:pick){if(!first)o<<',';first=false;o<<'['<<p[i].x<<','<<p[i].y<<']';}
  for(int i:pick)for(int j:pick)if(i!=j)pal.insert(d[i][j]);
  o<<"],\"palette\":[";first=true;for(int x:pal){if(!first)o<<',';first=false;o<<x;}
  o<<"],\"invariant\":\""<<key<<"\"}";representatives[key]=o.str();cout<<o.str()<<'\n';cout.flush();
 }
 void dfs(const vector<Option>&opts,int slack){
  ++nodes;++totalnodes;int need=target-(int)pick.size();if(!need){save();return;}if((int)opts.size()<need)return;
  if(pick.size()>=3&&!bound(opts,need,slack))return;
  for(int t=0;t+need<=(int)opts.size();t++){
   const auto&next=opts[t];int s=next.i;for(int j=0;j<next.need.n;j++)known[next.need.a[j]]=true;
   vector<Option>tail;
   for(int u=t+1;u<(int)opts.size();u++){
    int v=opts[u].i;if(d[s][v]>D)continue;Option x;x.i=v;
    for(int j=0;j<opts[u].need.n;j++)if(!known[opts[u].need.a[j]])x.need.add(opts[u].need.a[j]);
    if(!known[d[s][v]])x.need.add(d[s][v]);if(x.need.n<=slack-next.need.n)tail.push_back(x);
   }
   pick.push_back(s);dfs(tail,slack-next.need.n);pick.pop_back();for(int j=0;j<next.need.n;j++)known[next.need.a[j]]=false;
  }
 }
 Search(Point b,int nn,int kk):D(norm({0,0},b)),target(nn),k(kk){
  p={{0,0},b};int B=1;while(3*B*B<=4*D)++B;
  for(int x=-B;x<=B;x++)for(int y=-B;y<=B;y++){Point a{x,y};int d0=norm(a,p[0]),d1=norm(a,b);if(d0&&d1&&d0<=D&&d1<=D)p.push_back(a);}
  d.assign(p.size(),vector<int>(p.size()));for(int i=0;i<(int)p.size();i++)for(int j=0;j<i;j++)d[i][j]=d[j][i]=norm(p[i],p[j]);
  known.assign(4*D+10,false);known[D]=true;pick={0,1};vector<Option>opts;
  for(int i=2;i<(int)p.size();i++){Option x;x.i=i;for(int j:{0,1})if(!known[d[i][j]])x.need.add(d[i][j]);if(x.need.n<=k-1)opts.push_back(x);}
  stable_sort(opts.begin(),opts.end(),[](const auto&a,const auto&b){return a.need.n>b.need.n;});dfs(opts,k-1);
 }
};
int main(int argc,char**argv){if(argc!=5&&argc!=6)return 2;emitAll=argc==6&&string(argv[5])=="all";int lo=atoi(argv[1]),hi=atoi(argv[2]),n=atoi(argv[3]),k=atoi(argv[4]);if(hi>400||k>12||n>20||lo<1)return 2;
 map<int,vector<Point>>v;for(int x=1;x*x<=hi;x++)for(int y=0;y<=x;y++){int d=norm({0,0},{x,y});if(lo<=d&&d<=hi)v[d].push_back({x,y});}
 for(auto&[d,ps]:v)for(Point b:ps){Search s(b,n,k);cerr<<"D="<<d<<" endpoint="<<b.x<<','<<b.y<<" nodes="<<s.nodes<<" completions="<<s.hits<<" distinct_invariants="<<representatives.size()<<'\n';}
 cerr<<"FINAL nodes="<<totalnodes<<" completions="<<totalcompletions<<" invariants="<<representatives.size()<<'\n';
}
