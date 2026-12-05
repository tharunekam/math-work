#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
struct Input { int c,m; bool done=false; };
int mode(int k,int n) { return k==0 ? 0 : k==1 ? std::min(1,n) : n; }
int inside(int t,int i,int a) { return mode(t,i*(i-1)/2)+mode(a,i); }
int main() {
 std::vector<Input> pairs;int c,m;
 while(std::cin>>c>>m) pairs.push_back({c,m});
 int todo=pairs.size(); int bound=0; for(auto v:pairs)bound=std::max(bound,v.c);
 std::vector<std::vector<int>> by_c(bound+1);
 for(int i=0;i<todo;i++)by_c[pairs[i].c].push_back(i);
 for(int size=1;size<=2*bound && todo;size++) for(int a=0;a<=size/2 && todo;a++) {
  int b=size-a;
  if (b>bound)continue;
  for(int ia=0;ia<3;ia++)for(int ta=0;ta<3;ta++) for(int ib=0;ib<3;ib++)for(int tb=0;tb<3;tb++)for(int cross=0;cross<3;cross++){
   int full=1+inside(ia,a,ta)+inside(ib,b,tb)+mode(cross,a*b);
   if(full>bound || by_c[full].empty())continue;
   for(int id:by_c[full]){
    auto &v=pairs[id];if(v.done)continue;bool hit=false;
    for(int i=0;i<=a && !hit;i++)for(int j=0;j<=b;j++){
      int value=1+inside(ia,i,ta)+inside(ib,j,tb)+mode(cross,i*j);
      if(value==v.m){ hit=true;break; } if(value>v.m)break;
    }
    if(!hit){std::cout<<v.c<<' '<<v.m<<' '<<a<<' '<<b<<' '<<ia<<' '<<ta<<' '<<ib<<' '<<tb<<' '<<cross<<'\n'<<std::flush;v.done=true;todo--;}
   }
  }
 }
 for(auto v:pairs) if(!v.done)std::cout<<v.c<<' '<<v.m<<'\n';
}
