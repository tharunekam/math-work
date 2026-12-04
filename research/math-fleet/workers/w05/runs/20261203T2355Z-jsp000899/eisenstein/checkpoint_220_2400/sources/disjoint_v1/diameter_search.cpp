#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using namespace std;
struct Point { int x,y; };
int norm(Point a, Point b) {
  int x=a.x-b.x, y=a.y-b.y; return x*x+x*y+y*y;
}
int det(Point a, Point b, Point c) {
  return (a.x-c.x)*(b.y-c.y)-(b.x-c.x)*(a.y-c.y);
}
struct Need {
  array<short,32> label{};
  int size=0;
  bool has(int a) const {
    return find(label.begin(),label.begin()+size,a)!=label.begin()+size;
  }
  void add(int a) { if(!has(a)) label[size++]=a; }
};
struct Option { int i; Need needed; };
struct Search {
  int k, target, D;
  vector<Point> points;
  vector<vector<int>> dist;
  vector<int> chosen;
  vector<bool> known;
  long long nodes=0, colors=0;
  int width=0;
  int coordinate(int i,int axis) const {
    if(axis==0) return points[i].x;
    if(axis==1) return points[i].y;
    return points[i].x+points[i].y;
  }
  bool enoughRows(const vector<Option> &opts,int need) const {
    for(int axis=0;axis<3;axis++){
      int minimum=0,maximum=0;
      array<int,800> picked{},available{};
      for(int i:chosen){
        int c=coordinate(i,axis); minimum=min(minimum,c); maximum=max(maximum,c);
        ++picked[400+c];
      }
      for(const Option& o:opts) ++available[400+coordinate(o.i,axis)];
      int left=maximum-width, right=minimum, fit=0;
      for(int c=left;c<=left+width;c++)
        fit+=min(available[400+c],2-picked[400+c]);
      int best=fit;
      for(int c=left;c<right;c++){
        fit-=min(available[400+c],2-picked[400+c]);
        int e=c+width+1;fit+=min(available[400+e],2-picked[400+e]);
        best=max(best,fit);
      }
      if(best<need) return false;
    }
    return true;
  }
  bool found=false;
  bool rowBounds=true;
  bool compatible(const Option &a,const Option &b,int slack) const{
    int count=a.needed.size;
    for(int t=0;t<b.needed.size;t++) if(!a.needed.has(b.needed.label[t])) ++count;
    int d=dist[a.i][b.i];
    if(!known[d]&&!a.needed.has(d)&&!b.needed.has(d)) ++count;
    if(count>slack) return false;
    for(int s:chosen) if(!det(points[s],points[a.i],points[b.i])) return false;
    return true;
  }
  bool enoughColors(const vector<Option> &opts,int need,int slack){
    ++colors;
    vector<vector<int>> cl;
    for(int i=0;i<(int)opts.size();i++) {
      int j=0;
      for(;j<(int)cl.size();++j) {
        bool ok=true;
        for(int t:cl[j]) if (compatible(opts[i],opts[t],slack)) { ok=false; break; }
        if(ok) break;
      }
      if(j==(int)cl.size()) { cl.emplace_back();if((int)cl.size()>=need) return true; }
      cl[j].push_back(i);
    }
    return false;
  }
  // Each option stores the currently missing lengths between that point and
  // the chosen set. The increasing tail index makes subset enumeration unique.
  void dfs(const vector<Option> &opts,int slack){
    ++nodes;
    int need=target-(int)chosen.size();
    if(need==0) {
      found=true; cout<<"WITNESS "<<D<<" "<<k<<" ";
      for(int i:chosen) cout<<points[i].x<<","<<points[i].y<<" ";
      cout<<endl; return;
    }
    if((int)opts.size()<need) return;
    if(rowBounds && k>=10 && !enoughRows(opts,need)) return;
    // A selected completion must be a clique in the compatibility graph.
    if(chosen.size()>=3 && !enoughColors(opts,need,slack)) return;
    for(int t=0; t+need<=(int)opts.size() && !found;t++){
      const Option& next=opts[t]; int s=next.i;
      for(int j=0;j<next.needed.size;j++) known[next.needed.label[j]]=true;
      vector<Option> tail;
      for(int u=t+1;u<(int)opts.size();u++){
        int v=opts[u].i;
        bool good=true;
        for(int z:chosen) if(!det(points[s],points[v],points[z])) { good=false;break; }
        if(!good) continue;
        Option item; item.i=v;
        for(int j=0;j<opts[u].needed.size;j++) {
          int h=opts[u].needed.label[j];
          if(!known[h]) item.needed.add(h);
        }
        int h=dist[s][v];
        if(h>D) continue;
        if(!known[h]) item.needed.add(h);
        if(item.needed.size<=slack-next.needed.size) tail.push_back(item);
      }
      chosen.push_back(s);
      dfs(tail,slack-next.needed.size);
      chosen.pop_back();
      for(int j=0;j<next.needed.size;j++) known[next.needed.label[j]]=false;
    }
  }
  long long secondDiameterEdges=0;
  void searchTwoDiameters() {
    for(int a=2;a<(int)points.size() && !found;a++){
      for(int b=a+1;b<(int)points.size() && !found;b++){
        if(dist[a][b]!=D) continue;
        if(!det(points[0],points[a],points[b]) || !det(points[1],points[a],points[b])) continue;
        ++secondDiameterEdges;
        chosen={0,1,a,b};
        Need palette;
        for(size_t u=0;u<chosen.size();u++) for(size_t v=0;v<u;v++)
          palette.add(dist[chosen[u]][chosen[v]]);
        if(palette.size>k) continue;
        for(int h=0;h<palette.size;h++) known[palette.label[h]]=true;
        int slack=k-palette.size;
        vector<Option> options;
        for(int i=2;i<(int)points.size();i++) {
          if(i==a || i==b || dist[a][i]>D || dist[b][i]>D) continue;
          Option opt; opt.i=i;
          for(int c:chosen) {
            int d=dist[c][i]; if(!known[d]) opt.needed.add(d);
            if(opt.needed.size>slack) break;
          }
          if(opt.needed.size>slack) continue;
          bool collinear=false;
          for(size_t u=0;u<chosen.size();u++) for(size_t v=0;v<u;v++)
            if(!det(points[i],points[chosen[u]],points[chosen[v]])) collinear=true;
          if(!collinear) options.push_back(opt);
        }
        dfs(options,slack);
        for(int h=0;h<palette.size;h++) known[palette.label[h]]=false;
        known[D]=true;
      }
    }
  }
  Search(Point b,int kk,int nn,bool rowChecks,bool twoDiameters):k(kk),target(nn),D(norm({0,0},b)),rowBounds(rowChecks){
    while(3*(width+1)*(width+1)<=4*D) ++width;
    known.assign(4*D+10,false); known[D]=true;
    points={{0,0},b};
    int bound=width+1;
    for(int x=-bound;x<=bound;x++) for(int y=-bound;y<=bound;y++){
      Point v={x,y};
      if(det(v,points[0],b)&&norm(v,points[0])<=D&&norm(v,b)<=D) points.push_back(v);
    }
    dist.assign(points.size(),vector<int>(points.size()));
    for(int i=0;i<(int)points.size();i++) for(int j=0;j<i;j++)
      dist[i][j]=dist[j][i]=norm(points[i],points[j]);
    if(twoDiameters){ searchTwoDiameters(); return; }
    vector<Option> opts;
    for(int i=2;i<(int)points.size();i++){
      Option opt;opt.i=i;
      for(int j:{0,1}) if(!known[dist[i][j]]) opt.needed.add(dist[i][j]);
      if(opt.needed.size<=k-1) opts.push_back(opt);
    }
    stable_sort(opts.begin(),opts.end(),[&](const Option&a,const Option&b){return a.needed.size>b.needed.size;});
    chosen={0,1};
    dfs(opts,k-1);
  }
};
int main(int argc,char**argv){
  if(argc<4) return 2;
  int lo=atoi(argv[1]),hi=atoi(argv[2]),k=atoi(argv[3]);
  int target=(argc>4 ? atoi(argv[4]) : 2*k+2);
  if(k<1 || k>=30 || target<2 || hi>8100) return 2;
  map<int,vector<Point>> vec;
  for(int x=1;x*x<=hi;x++) for(int y=0;y<=x;y++){
    int d=norm({0,0},{x,y}); if(lo<=d && d<=hi) vec[d].push_back({x,y});
  }
  for(auto &[d,endpoints]:vec) for(Point b:endpoints) {
    auto start=chrono::steady_clock::now(); Search s(b,k,target,argc<=5 || string(argv[5])!="no-rows",argc>5 && string(argv[5])=="disjoint");
    cout<<"D="<<d<<" endpoint="<<b.x<<","<<b.y<<" lens="<<(s.points.size()-2)<<" k="<<k<<" target="<<s.target<<" nodes="<<s.nodes<<" ms="<<chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-start).count()<<" found="<<s.found<<endl;
    if(argc>5 && string(argv[5])=="disjoint") cout<<"second_diameter_edges="<<s.secondDiameterEdges<<endl;
    if(s.found)return 0;
  }
}
