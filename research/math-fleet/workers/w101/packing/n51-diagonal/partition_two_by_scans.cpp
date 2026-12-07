#define main boundary_filter_cli
#include "boundary_line_filter.cpp"
#undef main
#define main event_solver_cli
#include "axis_sweep.cpp"
#undef main
#include <unordered_map>
#include <chrono>
struct PairSearch {
  M whole; int a,b; long long budget;
  std::uint64_t count[8]{},nodes=0;
  std::vector<std::vector<M>> buckets;
  std::vector<int> labels;
  std::unordered_map<M,int> statuses;
  std::string placement[2];
  static int area(M m){int sum=0;for(;m;m&=m-1){int k=label(m);sum+=k*(k+1);}return sum;}
  int geometry(int s,M m,int which){
    Solver search{};search.side=s;search.n=std::popcount(m);search.limit=budget;search.rotate=true;
    for(M t=m;t;t&=t-1){int k=label(t);search.width.push_back(k);search.height.push_back(k+1);}
    bool found=search.run();nodes+=search.visits;
    if(found){std::ostringstream proof;int i=0;
      for(M t=m;t;t&=t-1,++i)proof<<" "<<label(t)<<","<<search.x[i]<<","<<search.y[i]<<","<<search.width[i]<<","<<search.height[i];
      placement[which]=proof.str();
    }
    return found?2:search.reached_limit?1:0;
  }
  void inspect(M m){
    M rem=whole^m;
    if(a==b && rem<m)return;
    ++count[0];
    if(std::popcount(m)<7||std::popcount(rem)<7)return;
    ++count[1];
    BoardChecks first{a,m},second{b,rem};
    if(!first.quick()||!second.quick())return;
    ++count[2];
    if(!first.crosses()||!second.crosses())return;
    ++count[3];
    if(!first.boundary(60000)||!second.boundary(60000))return;
    ++count[4];
    bool swap=std::popcount(m)>std::popcount(rem);
    int x=geometry(swap?b:a,swap?rem:m,0);
    if(!x)return;
    ++count[5];int y=geometry(swap?a:b,swap?m:rem,1);
    if(!y)return;
    if(x==2&&y==2){++count[6];std::cout<<"FULL "<<a<<" "<<b<<" "<<std::hex<<m<<" "<<rem<<std::dec<<" geometry "<<placement[0]<<" / "<<placement[1]<<"\n";}
    else{++count[7];std::cout<<"partial "<<std::hex<<m<<" "<<rem<<std::dec<<" "<<x<<" "<<y<<"\n";}
  }
  void half(int at,int end,int sum,M m,bool left){
    if(at==end){
      if(left)buckets[sum].push_back(m);
      else for(M part:buckets[a*a-sum])inspect(part|m);
      return;
    }
    half(at+1,end,sum,m,left);
    int k=labels[at];int next=sum+k*(k+1);
    if(next<=a*a)half(at+1,end,next,m|(M(1)<<(k-1)),left);
  }
  void run(){
    if(area(whole)!=a*a+b*b)throw std::runtime_error("bad area");
    for(M bits=whole;bits;bits&=bits-1)labels.push_back(label(bits));
    int mid=labels.size()/2;buckets.resize(a*a+1);half(0,mid,0,0,true);half(mid,labels.size(),0,0,false);
    std::cout<<"summary "<<std::hex<<whole<<std::dec<<" "<<a<<" "<<b<<" "<<budget;
    for(auto v:count)std::cout<<" "<<v;std::cout<<" "<<nodes<<std::endl;
  }
};
int main(){
  M m;int a,b;long long budget;
  while(std::cin>>std::hex>>m>>std::dec>>a>>b>>budget){PairSearch search{m,a,b,budget};search.run();}
}
