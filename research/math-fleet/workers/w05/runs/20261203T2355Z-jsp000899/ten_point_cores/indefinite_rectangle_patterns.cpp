#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
set<string> known;
int A,C,W,H,offset;vector<pair<int,int>>points;vector<vector<int>>dist;vector<int>pick;vector<bool>used;long long nodes=0,hits=0;
string invariant(){
 map<int,vector<int>>ds;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++){int d=dist[pick[i]][pick[j]];if(!ds.count(d))ds[d]=vector<int>(10);ds[d][i]++;ds[d][j]++;}
 vector<int>es;vector<vector<pair<int,int>>>stars(10);
 for(auto&[d,v]:ds){int e=accumulate(v.begin(),v.end(),0)/2;es.push_back(e);for(int i=0;i<10;i++)stars[i].push_back({e,v[i]});}
 sort(es.begin(),es.end());for(auto&s:stars)sort(s.begin(),s.end());sort(stars.begin(),stars.end());ostringstream o;for(int e:es)o<<e<<',';o<<';';for(auto&s:stars){for(auto[e,d]:s)o<<e<<':'<<d<<',';o<<';';}return o.str();
}
void save(){
 hits++;string key=invariant();if(!known.insert(key).second)return;cout<<"{\"family\":\"indefinite_grid\",\"norm_coefficients\":["<<A<<','<<-C<<"],\"points\":[";bool f=true;
 for(int i:pick){if(!f)cout<<',';f=false;cout<<'['<<points[i].first<<','<<points[i].second<<']';}cout<<"],\"matrix\":[";f=true;set<int>pal;for(int i:pick)for(int j:pick)if(i!=j)pal.insert(dist[i][j]);vector<int>pv(pal.begin(),pal.end());
 for(int i:pick){if(!f)cout<<',';f=false;cout<<'[';bool f2=true;for(int j:pick){if(!f2)cout<<',';f2=false;cout<<(i==j?0:1+int(lower_bound(pv.begin(),pv.end(),dist[i][j])-pv.begin()));}cout<<']';}cout<<"],\"palette\":[";f=true;for(int d:pv){if(!f)cout<<',';f=false;cout<<d-offset;}cout<<"],\"invariant\":\""<<key<<"\"}\n";cout.flush();
}
void dfs(const vector<int>& opts,int slots){
 nodes++;int need=10-pick.size();if(!need){save();return;}if(int(opts.size())<need)return;
 for(int j=0;j+need<=int(opts.size());j++){
  int v=opts[j];vector<int>add;for(int i:pick){int d=dist[i][v];if(d==offset){add.assign(7,d);break;}if(!used[d]&&find(add.begin(),add.end(),d)==add.end())add.push_back(d);}
  if(int(add.size())>slots)continue;for(int d:add)used[d]=true;pick.push_back(v);vector<int>tail;
  for(int k=j+1;k<int(opts.size());k++){int q=opts[k];set<int>req;for(int i:pick){int d=dist[i][q];if(d==offset){req.clear();for(int sentinel=0;sentinel<7;++sentinel)req.insert(-1-sentinel);break;}if(!used[d])req.insert(d);}if(int(req.size())<=slots-int(add.size()))tail.push_back(q);}
  dfs(tail,slots-add.size());pick.pop_back();for(int d:add)used[d]=false;
 }
}
int main(int argc,char**argv){if(argc!=4)return 2;W=stoi(argv[1]);H=stoi(argv[2]);ifstream file(argv[3]);string s;while(getline(file,s))known.insert(s);size_t initial=known.size();set<pair<int,int>>ratios;set<int>xs,ys;
 for(int i=0;i<W;i++)for(int j=0;j<W;j++)if(i*i>j*j)xs.insert(i*i-j*j);for(int i=0;i<H;i++)for(int j=0;j<H;j++)if(i*i>j*j)ys.insert(i*i-j*j);
 for(int a:xs)for(int c:ys){int g=gcd(a,c);ratios.insert({c/g,a/g});}
 for(int x=0;x<W;x++)for(int y=0;y<H;y++)points.push_back({x,y});
 for(auto[a,c]:ratios){A=a;C=c;offset=C*H*H;int n=points.size();dist.assign(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<i;j++){int x=points[i].first-points[j].first,y=points[i].second-points[j].second;dist[i][j]=dist[j][i]=offset+A*x*x-C*y*y;}used.assign(A*W*W+C*H*H+1,false);pick.clear();vector<int>opts(n);iota(opts.begin(),opts.end(),0);dfs(opts,6);}
 cerr<<"ratios="<<ratios.size()<<" nodes="<<nodes<<" hits="<<hits<<" new_invariants="<<(known.size()-initial)<<'\n';
}
