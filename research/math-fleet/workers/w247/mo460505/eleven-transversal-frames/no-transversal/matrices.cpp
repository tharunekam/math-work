#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
using Row=std::array<int,13>;
struct Census{
 int t,n,wanted;
 std::array<Row,6> a{};
 std::array<std::uint64_t,7> prefixes{},counts{};
 std::ofstream lines;
 Census(int t,int w,const char* path):t(t),n(13-t),wanted(w),lines(path){}
 bool canon(int depth,int used,int d,const Row& order,const Row& groups){
  if(d==depth)return true;
  for(int r=0;r<depth;r++)if(!(used&(1<<r))){
   Row nxt{},nextGroup{};int pos=0,grp=0,cmp=0;
   for(int b=0;b<n;){
    int e=b+1;while(e<n&&groups[e]==groups[b])e++;
    for(int z=0;z<=3;z++){
     const int start=pos;
     for(int j=b;j<e;j++)if(a[r][order[j]]==z){
      if(!cmp)cmp=z-a[d][pos];
      nxt[pos]=order[j];nextGroup[pos++]=grp;
     }
     if(pos>start)grp++;
    }
    b=e;
   }
   if(cmp<0)return false;
   if(cmp==0&&!canon(depth,used|(1<<r),d+1,nxt,nextGroup))return false;
  }
  return true;
 }
 bool canonical(int depth){Row order{},group{};std::iota(order.begin(),order.end(),0);return canon(depth,0,0,order,group);}
 std::array<int,4> profile(bool arc){return arc?std::array<int,4>{5,3-t,5,0}:std::array<int,4>{4,6-t,2,1};}
 void append(int d,int arcs,const Row& sum,const Row& groups){
  prefixes[d]++;
  if(d==5){
   auto& v=a[d];std::array<int,4> sig{};
   for(int j=0;j<n;j++){
    v[j]=6-sum[j];if(v[j]<0||v[j]>3)return;sig[v[j]]++;
    if(j&&groups[j]==groups[j-1]&&v[j]<v[j-1])return;
   }
   if(sig!=profile(true)&&sig!=profile(false))return;
   const int final=arcs+(sig==profile(true));
   if(wanted>=0&&final!=wanted)return;
   for(int i=0;i<d;i++)if(std::inner_product(v.begin(),v.begin()+n,a[i].begin(),0)!=11-t)return;
   if(!canonical(6))return;
   prefixes[6]++;int full=t;
   for(int j=0;j<n;j++){bool yes=true;for(int i=0;i<6;i++)yes&=a[i][j]==1;full+=yes;}
   if(full!=t)return;
   counts[final]++;
   for(int i=0;i<6;i++){
    if(i)lines<<'/';
    for(int j=0;j<n;j++)lines<<a[i][j];
   }
   lines<<'\n';return;
  }
  for(bool arc:{true,false}){
   const int na=arcs+arc;if(wanted>=0&&(na>wanted||na+5-d<wanted))continue;
   auto allot=profile(arc);Row dots{};place(d,na,0,sum,groups,allot,dots);
  }
 }
 void place(int d,int arcs,int j,const Row& sum,const Row& groups,std::array<int,4>& allot,Row& dots){
  auto& v=a[d];
  if(j==n){
   for(int i=0;i<d;i++)if(dots[i]!=11-t)return;
   if(!canonical(d+1))return;
   Row nextSum{},nextGroup{};
   for(int k=0;k<n;k++){
    nextSum[k]=sum[k]+v[k];
    nextGroup[k]=k?nextGroup[k-1]+(groups[k]!=groups[k-1]||v[k]!=v[k-1]):0;
   }
   append(d+1,arcs,nextSum,nextGroup);return;
  }
  const int low=j&&groups[j]==groups[j-1]?v[j-1]:0;
  for(int z=low;z<=3;z++){
   if(!allot[z]||sum[j]+z>6||sum[j]+z+3*(5-d)<6)continue;
   bool good=true;for(int i=0;i<d;i++)if(dots[i]+a[i][j]*z>11-t)good=false;
   if(!good)continue;
   v[j]=z;allot[z]--;for(int i=0;i<d;i++)dots[i]+=a[i][j]*z;
   place(d,arcs,j+1,sum,groups,allot,dots);
   for(int i=0;i<d;i++)dots[i]-=a[i][j]*z;allot[z]++;
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 Census c(std::stoi(argv[1]),std::stoi(argv[2]),argv[3]);
 if(!c.lines||c.t<0||c.t>3||c.wanted < -1||c.wanted>6)return 2;
 Row empty{};c.append(0,0,empty,empty);
 for(auto x:c.prefixes)std::cout<<x<<" ";std::cout<<"\n";
 for(auto x:c.counts)std::cout<<x<<" ";std::cout<<"\n";
}
