#include "model.hpp"
int main(int argc,char**argv){
 if(argc<4)return 2;
 int q=atoi(argv[1]),maxgroups=atoi(argv[2]),arg=atoi(argv[3]);
 int poly=q==32?0x409:q==128?0x402b:q==512?0x40027:q==2048?0x400003:0;
 assert(poly);
 Model m(q,poly);int L=arg>0?min(arg,m.V/2):m.V/16;
 vector<int> hist(maxgroups+1),fewest;int minseen=maxgroups,largest_r=0,max_group_size=0;
 uint64_t numGroups=0,cls=0,digest=1469598103934665603ULL;
 vector<int> used(2*q,-1);
 // A stamp tied to a is enough because used[] only records completed groups.
 for(int a=0;a<m.V;a++){
  int k=0;
  Intervals active{{0,m.V}};vector<Row> group;
  for(int r=1;r<=L&&k<maxgroups;r++){
   Row row;
   if(!m.row(a,r,row))continue;
   bool free=true;for(int id:row.vertex)if(used[id]==a){free=false;break;}
   if(!free)continue;
   Intervals next=m.intersect(active,row);
   if(next==active)continue;
   active.swap(next);group.push_back(row);
   if(!active.empty())continue;
   m.check(group);
   for(const Row& z:group)for(int id:z.vertex){used[id]=a;}
   for(const Row& z:group){digest^=(uint64_t)(a+1)*m.V+z.r;digest*=1099511628211ULL;}
   k++;numGroups++;cls+=group.size();max_group_size=max(max_group_size,(int)group.size());largest_r=max(largest_r,r);
   group.clear();active={{0,m.V}};
  }
  hist[k]++;
  if(k<minseen){minseen=k;fewest.clear();}
  if(k==minseen && fewest.size()<32)fewest.push_back(a);
 }
 cout<<"{\"q\":"<<q<<",\"period\":"<<m.V<<",\"r_limit\":"<<L<<",\"group_cap\":"<<maxgroups
     <<",\"certified_missing_minimum\":"<<minseen<<",\"histogram\":[";
 for(size_t i=0;i<hist.size();i++){if(i)cout<<",";cout<<hist[i];}
 cout<<"],\"first_minimum_examples\":[";
 for(size_t i=0;i<fewest.size();i++){if(i)cout<<",";cout<<fewest[i];}
 cout<<"],\"certified_groups\":"<<numGroups<<",\"certified_r_classes_in_groups\":"<<cls
     <<",\"largest_used_r\":"<<largest_r<<",\"max_group_size\":"<<max_group_size<<",\"fnv64\":\""<<hex<<digest<<"\"}"<<endl;
}
