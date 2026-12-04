#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using Mask = uint64_t;
using Weight = int64_t;
constexpr std::array<int,8> tail = {5,10,17,22,8,-1,-4,-13};
constexpr std::array<int,8> head = {9,4,-3,-8,2,11,14,23};
constexpr int jump[] = {-6,-20,-6,36,18,4,-30,12};
constexpr int mx = 64;
Mask bit(int i) { return Mask{1}<<i; }
struct Search {
 int t,n,cap,found=0,limit;
 int row[mx], col[mx], follows[mx], chosen[mx];
 int rows_index(int v) { return std::find(row,row+n,v)-row; }
 Mask can[mx], rawcol[mx]; Weight w[mx][mx],den;
 std::mt19937 rng;
 int64_t left, explored=0;
 bool stop=false;
 std::vector<int> sources={8,10,12,14},sinks={2,4,6};
 std::set<std::vector<int>> wirings;
 int sink_id(int v) const {return std::find(sinks.begin(),sinks.end(),v)-sinks.begin();}
 void prepare(int phase,int seed,int requested){
  t=phase;rng.seed(seed);limit=requested;cap=t+15;
  std::vector<int> out,in;
  for(int v=1;v<=cap;v++){
   bool freeout=true,freein=true;
   for(int k=0;k<8;k++){
    if(v>=t+tail[k] && (v-t-tail[k])%8==0)freeout=false;
    if(v>=t+head[k] && (v-t-head[k])%8==0)freein=false;
   }
   if(freeout && sink_id(v)==int(sinks.size()))out.push_back(v);
   if(freein && std::find(sources.begin(),sources.end(),v)==sources.end())in.push_back(v);
  }
  if(in.size()!=out.size() || out.size()>=64){std::cerr<<"unsupported or unbalanced slots"<<std::endl;std::exit(2);}
  n=out.size();std::copy(out.begin(),out.end(),row);std::copy(in.begin(),in.end(),col);
  for(int j=0;j<n;j++){
   int v=col[j];while(v<=cap+60 && sink_id(v)==int(sinks.size()) && rows_index(v)==n){v+=jump[(v-t+8*128)%8];if(v<1)std::abort();}
   follows[j]=rows_index(v);
  }
 }
 bool augment(int i,Mask &seen,std::array<int,mx>& mate){
  for(Mask avail=can[i]&~seen;avail;avail&=avail-1){
   int j=std::countr_zero(avail);if(seen&bit(j))continue;seen|=bit(j);
   if(mate[j]<0||augment(mate[j],seen,mate)){mate[j]=i;return true;}
  }return false;
 }
 bool setup(Weight d){
  den=d;std::fill(rawcol,rawcol+n,0);std::fill(chosen,chosen+n,-1);
  for(int i=0;i<n;i++){
   can[i]=0;
   for(int j=0;j<n;j++){int diff=row[i]*row[i]-col[j]*col[j];
    if(diff && !(d%diff) && follows[j]!=i){can[i]|=bit(j);rawcol[j]|=bit(i);w[i][j]=d/diff;}
   }if(!can[i])return false;
  }
  std::array<int,mx>mate;mate.fill(-1);
  for(int j=0;j<n;j++)if(!rawcol[j])return false;
  for(int i=0;i<n;i++){Mask seen=0;if(!augment(i,seen,mate))return false;}
  return true;
 }
 bool cycle(int i,int j){
  int v=follows[j];
  while(v<n){if(v==i)return true;if(chosen[v]<0)break;v=follows[chosen[v]];}
  return false;
 }
 bool record(){
  std::vector<int>v=sources;v.insert(v.end(),{t+96,t+104,t+112,t+97,t+105});
  for(int&x:v){int steps=0;
   while(sink_id(x)==int(sinks.size()) && !(x>cap&&(x-t)%8==3)){
    int i=rows_index(x);x=i<n?col[chosen[i]]:x+jump[(x-t+8*128)%8];if(x<=0||++steps>4096)std::abort();
   }
   int sink=sink_id(x);x=sink<int(sinks.size())?sink:int(sinks.size())+((x-t-3)%48)/8;
  }
  if(std::set<int>(v.begin(),v.end()).size()!=v.size())std::abort();
  if(!wirings.insert(v).second)return false;
  std::cout<<t<<' '<<den;
  for(int i=0;i<n;i++)std::cout<<' '<<row[i]<<','<<col[chosen[i]];
  std::cout<<std::endl;return ++found>=limit;
 }
 bool dfs(Mask rows, Mask cols,Weight cost){
  if(--left<0)return false;
  if(!rows)return !cost&&record();
  int best=128,ix=-1;bool forrow=true;Mask options=0;Weight low=0,high=0;
  for(Mask q=rows;q;q&=q-1){int i=std::countr_zero(q);Mask s=can[i]&cols;int count=std::popcount(s);
   if(!s)return false;
   if(count<best){best=count;ix=i;options=s;forrow=true;}
   Weight lo=den,hi=-den;for(Mask u=s;u;u&=u-1){Weight val=w[i][std::countr_zero(u)];lo=std::min(lo,val);hi=std::max(hi,val);}low+=lo;high+=hi;
  }
  if(cost+low>0||cost+high<0)return false;
  for(Mask q=cols;q;q&=q-1){int j=std::countr_zero(q);Mask s=rawcol[j]&rows;if(!s)return false;
   int count=std::popcount(s);if(count<best){best=count;ix=j;options=s;forrow=false;}
  }
  int choices[mx],count=0;for(Mask u=options;u;u&=u-1)choices[count++]=std::countr_zero(u);
  std::shuffle(choices,choices+count,rng);
  for(int k=0;k<count;k++){int i=forrow?ix:choices[k],j=forrow?choices[k]:ix;
   if(cycle(i,j))continue;chosen[i]=j;
   if(dfs(rows^bit(i),cols^bit(j),cost+w[i][j]))return true;
   chosen[i]=-1;if(left<0)break;
  }return false;
 }
};
std::vector<int> parse_labels(const char* arg){
 std::istringstream input(arg);std::vector<int>labels;std::string token;
 while(std::getline(input,token,',')){int v=std::stoi(token);if(v<1||std::find(labels.begin(),labels.end(),v)!=labels.end())std::exit(2);labels.push_back(v);}
 return labels;
}
int main(int argc,char**argv){
 if(argc<5)return 2;Search s;int t=atoi(argv[1]),seed=atoi(argv[2]),budget=atoi(argv[3]);if(argc==8){s.sources=parse_labels(argv[6]);s.sinks=parse_labels(argv[7]);}else if(argc>6)return 2;
 if(s.sources.size()!=s.sinks.size()+1)return 2;
 for(int x:s.sources)for(int b:head)if(x>=t+b&&(x-t-b)%8==0){std::cerr<<"specified source already has an incoming frozen edge"<<std::endl;return 2;}
 for(int x:s.sinks)for(int a:tail)if(x>=t+a&&(x-t-a)%8==0){std::cerr<<"specified sink already has an outgoing frozen edge"<<std::endl;return 2;}
 s.prepare(t,seed,atoi(argv[4]));
 std::vector<Weight>ds={1};for(auto [p,power]:std::vector<std::pair<int,int>>{{2,8},{3,5},{5,3},{7,2},{11,1},{13,1},{17,1},{19,1},{23,1},{29,1},{31,1}}){
  size_t len=ds.size();Weight mult=1;
  for(int i=1;i<=power;i++){mult*=p;for(size_t k=0;k<len;k++)if(ds[k]*mult<=600000000)ds.push_back(ds[k]*mult);}
 }
 std::sort(ds.begin(),ds.end());std::vector<Weight>feasible;
 for(auto d:ds)if(s.setup(d))feasible.push_back(d);
 std::cerr<<"phase "<<t<<" size "<<s.n<<" denominators "<<feasible.size()<<std::endl;
 if(seed!=1){for(size_t i=0;i<feasible.size();i+=32)std::shuffle(feasible.begin()+i,feasible.begin()+std::min(i+32,feasible.size()),s.rng);}
 if(argc>5)feasible.resize(std::min(feasible.size(),size_t(atoi(argv[5]))));
 for(auto d:feasible){s.setup(d);s.left=budget;if(s.dfs(bit(s.n)-1,bit(s.n)-1,0))return 0;}
 return s.found?0:1;
}
