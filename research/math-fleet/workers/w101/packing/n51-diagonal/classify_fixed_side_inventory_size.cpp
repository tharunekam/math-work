#define main boundary_filter_cli
#include "boundary_line_filter.cpp"
#undef main
#define main event_solver_cli
#include "axis_sweep.cpp"
#undef main
struct Part { M mask; int count; };
struct FixedSide {
  int n,side,minimum,maximum; long long budget;
  std::vector<std::vector<Part>> left;
  std::uint64_t stats[8]{},nodes=0;
  void test(M m){
    ++stats[0];
    BoardChecks filter{side,m};
    if(!filter.quick())return;
    ++stats[1];if(!filter.crosses())return;
    ++stats[2];if(!filter.boundary(120000))return;
    ++stats[3];
    Solver solver{};solver.side=side;solver.n=std::popcount(m);solver.limit=budget;solver.rotate=true;
    for(M t=m;t;t&=t-1){int k=label(t);solver.width.push_back(k);solver.height.push_back(k+1);}
    bool found=solver.run();nodes+=solver.visits;
    if(found){
      ++stats[4];std::cout<<"witness "<<side<<" "<<std::hex<<m<<std::dec;int i=0;
      for(M t=m;t;t&=t-1,++i)std::cout<<" "<<label(t)<<","<<solver.x[i]<<","<<solver.y[i]<<","<<solver.width[i]<<","<<solver.height[i];
      std::cout<<"\n";
    } else if(solver.reached_limit){++stats[5];std::cout<<"partial "<<side<<" "<<std::hex<<m<<std::dec<<"\n";}
    else ++stats[6];
  }
  void walk(int k,int end,int area,int count,M mask,bool lhs){
    if(k==end||count==maximum){
      if(lhs)left[area].push_back({mask,count});
      else for(const auto& p:left[side*side-area])if(p.count+count>=minimum&&p.count+count<=maximum)test(p.mask|mask);
      return;
    }
    walk(k+1,end,area,count,mask,lhs);
    int next=area+k*(k+1);
    if(next<=side*side)walk(k+1,end,next,count+1,mask|(M(1)<<(k-1)),lhs);
  }
  void run(){
    left.resize(side*side+1);int mid=n/2+1;
    walk(1,mid,0,0,0,true);walk(mid,n+1,0,0,0,false);
    std::cout<<"summary "<<n<<" "<<side<<" "<<minimum<<" "<<maximum;
    for(auto v:stats)std::cout<<" "<<v;std::cout<<" "<<nodes<<std::endl;
  }
};
int main(){
  int n,s,mi,ma;long long budget;
  while(std::cin>>n>>s>>mi>>ma>>budget){
    if(n<1||n>63||s<=0||s>MaxSide||mi<1||ma<mi||budget<=0)return 2;
    FixedSide f{n,s,mi,ma,budget};f.run();
  }
  return 0;
}
