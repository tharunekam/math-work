#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <queue>
#include <vector>

using Mat = std::array<int,4>;
int main(int argc,char**argv) {
  int maxn=argc>1 ? std::atoi(argv[1]):40;
  assert(2<=maxn && maxn<100);
  std::cout<<"n,d,lower_size,higher_size,maximum_matching,witness_size,witness_neighbors,witness_indices\n";
  for(int n=2;n<=maxn;n++) {
    auto mod=[n](int a){return (a%n+n)%n;};
    auto id=[n](Mat q){return ((q[0]*n+q[1])*n+q[2])*n+q[3];};
    std::vector<int> idx(n*n*n*n,-1);
    std::vector<Mat> mat;
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)for(int d=0;d<n;d++)
      if(mod(a*d-b*c)==1) {Mat q{a,b,c,d};idx[id(q)]=mat.size();mat.push_back(q);}
    std::vector<std::array<int,8>> adj(mat.size());
    for(size_t i=0;i<mat.size();i++){
      auto [a,b,c,d]=mat[i];
      adj[i]={idx[id({b,mod(-a),d,mod(-c)})],idx[id({mod(-b),a,mod(-d),c})],
        idx[id({a,mod(a+b),c,mod(c+d)})],idx[id({a,mod(b-a),c,mod(d-c)})],
        idx[id({mod(-c),mod(-d),a,b})],idx[id({c,d,mod(-a),mod(-b)})],
        idx[id({mod(a+c),mod(b+d),c,d})],idx[id({mod(a-c),mod(b-d),c,d})]};
    }
    int one=idx[id({1,0,0,1})];
    std::vector<int> dist(mat.size(),-1),queue{one};
    dist[one]=0;
    for(size_t p=0;p<queue.size();p++)for(int j=0;j<4;j++){
      int y=adj[queue[p]][j]; if(dist[y]<0){dist[y]=dist[queue[p]]+1;queue.push_back(y);}
    }
    for(size_t v=0;v<mat.size();v++)for(int y:adj[v])assert(std::abs(dist[v]-dist[y])<=1);
    assert(queue.size()==mat.size()); int diameter=dist[queue.back()];
    std::vector<std::vector<int>> levels(diameter+1);
    for(int v:queue) levels[dist[v]].push_back(v);
    const int peak=std::max_element(levels.begin(),levels.end(),[](const auto& x,const auto& y){return x.size()<y.size();})-levels.begin();
    for(int d=peak;d<diameter;d++) {
      const auto& src=levels[d+1];const auto& dst=levels[d];
      std::vector<int> mate(mat.size(),-1),step(mat.size(),-1);
      int matching=0;
      while(true){
        std::queue<int> todo;
        for(int v:src)if(mate[v]<0){step[v]=0;todo.push(v);}else step[v]=-1;
        bool augmentable=false;
        while(!todo.empty()){
          int v=todo.front();todo.pop();
          for(int u:adj[v])if(dist[u]==d){
            int w=mate[u];
            if(w<0) augmentable=true;
            else if(step[w]<0) {step[w]=step[v]+1;todo.push(w);}
          }
        }
        if(!augmentable)break;
        std::function<bool(int)> augment=[&](int v){
          for(int u:adj[v])if(dist[u]==d){
            int w=mate[u];
            if(w<0 || (step[w]==step[v]+1 && augment(w))){mate[u]=v;mate[v]=u;return true;}
          }
          step[v]=-1;return false;
        };
        int before=matching;
        for(int v:src)if(mate[v]<0 && augment(v)) ++matching;
        assert(matching>before);
      }
      std::vector<int> X,Y;
      if(matching<(int)src.size()){
        std::vector<bool> reached(mat.size());
        for(int v:src)if(mate[v]<0){reached[v]=true;X.push_back(v);}
        for(size_t i=0;i<X.size();i++)for(int u:adj[X[i]])if(dist[u]==d&&!reached[u]){
          reached[u]=true;Y.push_back(u);int w=mate[u];assert(w>=0);
          if(!reached[w]){reached[w]=true;X.push_back(w);}
        }
        assert(X.size()-Y.size()==src.size()-matching);
      }
      std::cout<<n<<','<<d<<','<<dst.size()<<','<<src.size()<<','<<matching<<','<<X.size()<<','<<Y.size()<<',';
      if(!X.empty() && X.size()<=16){for(int v:X)std::cout<<id(mat[v])<<' ';std::cout<<"/ ";for(int u:Y)std::cout<<id(mat[u])<<' ';}
      std::cout<<'\n';
    }
  }
}
