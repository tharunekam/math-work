#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <stdexcept>
using U=std::uint64_t;
using Widths=std::bitset<337>;
struct Pair {U used,flipped;};
struct Solver {
 int side,n,mid,limit,columnLimit;U full,lowMask;std::vector<int> labels;
 std::vector<Widths> lo,hi;std::vector<int> releases,y,w,h,x,floor;
 enum Verdict{No,Open,Yes};std::uint64_t nodes=0,axis=0,columns=0,globalNodes=0,globalAxis=0,globalColumns=0;
 void init(){
  std::cin>>side>>limit>>columnLimit>>n;if(n<2||n>38||side>336)throw std::runtime_error("board bounds");labels.resize(n);for(int& k:labels)std::cin>>k;
  if(!std::is_sorted(labels.begin(),labels.end())||std::adjacent_find(labels.begin(),labels.end())!=labels.end())throw std::runtime_error("label order");
  int area=0;for(int k:labels)area+=k*(k+1);if(area!=side*side)throw std::runtime_error("area");
  mid=n/2;lowMask=(U(1)<<mid)-1;full=(U(1)<<n)-1;make(lo,0,mid,false);make(hi,mid,n,true);
  releases.resize(side+1);floor.resize(side);y.resize(n);x.resize(n);w.resize(n);h.resize(n);
 }
 void make(std::vector<Widths>& t,int start,int stop,bool reverse){
  t.resize(U(1)<<(stop-start));t[0].set(reverse?side:0);
  for(U m=1;m<t.size();m++){U b=m&-m;int i=start+std::countr_zero(b),k=labels[i];Widths q=t[m^b];
   if(reverse){t[m]=q|(q>>k);if(i+1<n)t[m]|=q>>(k+1);}else{t[m]=q|(q<<k);if(i+1<n)t[m]|=q<<(k+1);}}
 }
 bool reaches(U mask,int gap)const{return gap>=0&&gap<=side&&(lo[mask&lowMask]&(hi[mask>>mid]>>(side-gap))).any();}
 bool projectCuts(int first,U rem)const{
  int gap=0;for(int j=first;j<side;++j)if(releases[j]){gap+=releases[j];if(!reaches(rem,gap))return false;}return gap==0;
 }
 Verdict place(U rem){
  ++columns;++globalColumns;if(columns>unsigned(columnLimit))return Open;
  if(!rem)return *std::min_element(floor.begin(),floor.end())==side?Yes:No;
  int a=std::min_element(floor.begin(),floor.end())-floor.begin(),b=a+1,row=floor[a];
  while(b<side&&floor[b]==row)++b;
  for(U v=rem;v;v&=v-1){U bit=v&-v;int i=std::countr_zero(bit);if(y[i]!=row||w[i]>b-a)continue;
   std::fill(floor.begin()+a,floor.begin()+a+w[i],row+h[i]);x[i]=a;auto result=place(rem^bit);if(result==Yes)return Yes;
   std::fill(floor.begin()+a,floor.begin()+a+w[i],row);if(result==Open)return Open;}
  return No;
 }
 Verdict advance(int prev,U rem){
  ++nodes;++globalNodes;if(nodes>unsigned(limit))return Open;int j=prev+1;while(j<side&&!releases[j])++j;
  if(j==side){if(rem)return No;++axis;++globalAxis;std::fill(floor.begin(),floor.end(),0);return place(full);}
  if(releases[j]<0||!rem||!projectCuts(j,rem))return No;
  int i=std::bit_width(rem)-1;if(j+labels[i]+int(i+1==n)>=side)return No;
  return fill(j,releases[j],rem,rem);
 }
 Verdict fill(int row,int width,U rem,U options){
  if(!width)return advance(row,rem);if(!reaches(options,width))return No;
  for(U v=options;v;v&=v-1){U b=v&-v;int i=std::countr_zero(b),k=labels[i];if(k>width)break;
   for(int a=k;a<=k+(i+1<n);++a){const int height=2*k+1-a;if(a>width||row+height>=side)continue;
    y[i]=row;w[i]=a;h[i]=height;releases[row+height]+=a;Verdict z=fill(row,width-a,rem^b,v^b);releases[row+height]-=a;if(z!=No)return z;}}
  return No;
 }
 Verdict one(Pair bottom,Pair top){
  if(bottom.used&top.used)return No;nodes=axis=columns=0;std::fill(releases.begin(),releases.end(),0);
  for(int end=0;end<=1;end++){auto p=end?top:bottom;int total=0;
   for(U v=p.used;v;v&=v-1){U b=v&-v;int i=std::countr_zero(b),k=labels[i];w[i]=k+bool(p.flipped&b);h[i]=2*k+1-w[i];total+=w[i];
    y[i]=end?side-h[i]:0;releases[end?y[i]:h[i]]+=end?-w[i]:w[i];}
   if(total!=side)throw std::runtime_error("invalid edge");
  }
  U rem=full^(bottom.used|top.used);if(!projectCuts(1,rem))return No;return advance(0,rem);
 }
};
int main(int argc,char** argv){if(argc!=3&&argc!=4)return 2;Solver s;s.init();std::vector<Pair> rows;std::ifstream in(argv[1],std::ios::binary);Pair edge;
 while(in.read(reinterpret_cast<char*>(&edge),sizeof edge))rows.push_back(edge);std::ofstream out(argv[2],std::ios::binary);
 U disjoint=0,undecided=0,tried=0;const int mod=argc==4?std::stoi(argv[3]):1;const int total=rows.size();
 for(int i=0;i<total;++i)for(int j=i+1;j<total;++j){if(rows[i].used&rows[j].used)continue;++disjoint;if((disjoint-1)%mod)continue;++tried;auto v=s.one(rows[i],rows[j]);
  if(v==Solver::Yes){std::cout<<"witness "<<i<<" "<<j<<"\n";for(int k=0;k<s.n;k++)std::cout<<s.labels[k]<<" "<<s.x[k]<<" "<<s.y[k]<<" "<<s.w[k]<<" "<<s.h[k]<<"\n";return 0;}
  if(v==Solver::Open){++undecided;int pair[2]={i,j};out.write(reinterpret_cast<const char*>(pair),sizeof pair);}
 }
 std::cout<<"rows "<<total<<" disjoint "<<disjoint<<" tested "<<tried<<" cutoff "<<undecided<<" visits "<<s.globalNodes<<" complete_axes "<<s.globalAxis<<" column_nodes "<<s.globalColumns<<"\n";
}