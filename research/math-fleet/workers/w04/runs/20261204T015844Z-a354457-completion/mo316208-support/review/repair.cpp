// Min-conflicts degree-cover repair using ejection moves on disjoint tiles.
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>

struct Tile { std::vector<int> col; };
int main(int argc,char**argv){
  if(argc!=4) return 2;
  std::mt19937 rng(std::atoi(argv[1]));
  int seconds=std::atoi(argv[2]); std::string output=argv[3];
  int n,m;std::cin>>n>>m;
  std::vector<Tile> tiles(m);std::vector<std::vector<int>> options(n);
  for(int i=0;i<m;i++){int k;std::cin>>k;for(int j=0;j<k;j++){int c;std::cin>>c;tiles[i].col.push_back(c);options[c].push_back(i);}}
  std::vector<int> owner(n,-1),tabu(m,0),selected(m,0),penalty(n,0),tileweight(m,0),seen(m,0),weight(n);
  std::vector<int> globalbest;int best=n+1,holes=n,iteration=0,baseline=n+1;
  auto start=std::chrono::steady_clock::now();
  auto randn=[&](int k){return int(rng()%k);};
  auto insert=[&](int row){selected[row]=1;for(int c:tiles[row].col){if(owner[c]>=0)std::abort();owner[c]=row;holes--;}};
  auto remove=[&](int row){selected[row]=0;for(int c:tiles[row].col){if(owner[c]!=row)std::abort();owner[c]=-1;holes++;}};
  auto fresh=[&](){std::fill(owner.begin(),owner.end(),-1);std::fill(selected.begin(),selected.end(),0);holes=n;};
  auto rebalance=[&](){for(int c=0;c<n;c++) weight[c]=100+std::min(100,penalty[c]);
    for(int i=0;i<m;i++){int q=0;for(int c:tiles[i].col)q+=weight[c];tileweight[i]=q;}};
  rebalance();int countdown=0;
  while(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<seconds){
    iteration++;
    if(holes<best){best=holes;globalbest.clear();for(int i=0;i<m;i++)if(selected[i])globalbest.push_back(i);
      std::ofstream f(output);f<<"{\"holes\":"<<holes<<",\"iteration\":"<<iteration<<",\"row_ids\":[";
      for(size_t i=0;i<globalbest.size();i++)f<<(i?",":"")<<globalbest[i];f<<"],\"uncovered\":[";
      bool first=true;for(int c=0;c<n;c++)if(owner[c]<0){f<<(first?"":",")<<c;first=false;}f<<"]}\n";
      std::cerr<<"iteration "<<iteration<<" best holes "<<best<<'\n'; if(!best)break;
    }
    if(++countdown>18000){
      countdown=0;fresh();if(!globalbest.empty()&&randn(5))for(int r:globalbest)if(randn(100)<72)insert(r);
      std::fill(penalty.begin(),penalty.end(),0);rebalance();baseline=n+1;
    }
    if(holes<baseline)baseline=holes;
    if(iteration%240==0){for(int c=0;c<n;c++)if(owner[c]<0)penalty[c]+=3;rebalance();}
    std::vector<int> free;for(int c=0;c<n;c++)if(owner[c]<0)free.push_back(c);
    int c=free[randn(free.size())];
    if(randn(3)==0)for(int t=0;t<3;t++){int u=free[randn(free.size())];if(options[u].size()<options[c].size())c=u;}
    auto& list=options[c];int attempts=std::min(220,int(list.size()));int offset=randn(list.size()), chosen=-1;
    int bestscore=INT_MAX;std::array<int,16> conflicts{};
    for(int t=0;t<attempts;t++){
      int r=list[list.size()<=220?(offset+t)%list.size():randn(list.size())];int nc=0,score=-tileweight[r];
      for(int col:tiles[r].col){int s=owner[col];if(s<0)continue;
        bool found=false;for(int j=0;j<nc;j++)found|=conflicts[j]==s;
        if(!found){conflicts[nc++]=s;score+=tileweight[s];}}
      if(tabu[r]>iteration)score+=300;
      score+=randn(iteration%420<320?95:300);
      if(score<bestscore){chosen=r;bestscore=score;}
    }
    if(chosen<0)std::abort();for(int col:tiles[chosen].col)if(owner[col]>=0){int s=owner[col];remove(s);tabu[s]=iteration+6+randn(10);}
    insert(chosen);
  }
  std::cerr<<"finished "<<iteration<<" moves; best holes "<<best<<'\n';
}
