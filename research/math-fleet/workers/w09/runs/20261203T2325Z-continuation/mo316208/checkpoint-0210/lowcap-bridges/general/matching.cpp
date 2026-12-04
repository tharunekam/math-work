#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using I=std::int64_t;
struct Search {
 int n,entries,closed,limit,seed,max_denoms,budget,remaining,feasible=0;
 std::vector<I> rows,cols;std::vector<int> next,lower,entry,required,chosen,mate,mark;
 std::vector<char> used;
 std::vector<std::vector<int>> options,reverse;
 std::vector<std::vector<I>> w;
 std::set<std::vector<int>> found;
 std::mt19937 gen; I den;
 void read(){
  std::cin>>n>>entries>>closed>>limit>>seed>>max_denoms>>budget;gen.seed(seed);
  auto readn=[](auto& x,int m){x.resize(m);for(auto& a:x)std::cin>>a;};
  readn(rows,n);readn(cols,n);readn(next,n);readn(lower,n);readn(entry,entries);readn(required,entries);
  chosen.resize(n);mate.resize(n);mark.resize(n);used.resize(n);w.resize(n,std::vector<I>(n));
 }
 bool augment(int i,int stamp){
  for(int j:options[i])if(mark[j]!=stamp){
   mark[j]=stamp;if(mate[j]<0||augment(mate[j],stamp)){mate[j]=i;return true;}
  }return false;
 }
 bool setup(I d){
  den=d;options.assign(n,{});reverse.assign(n,{});std::fill(chosen.begin(),chosen.end(),-1);
  std::fill(used.begin(),used.end(),0);std::fill(mate.begin(),mate.end(),-1);std::fill(mark.begin(),mark.end(),-1);
  for(int i=0;i<n;i++){for(int j=0;j<n;j++){
   I a=rows[i],b=cols[j];if(a<0&&b<0)continue;if(a==b)continue;
   if(next[j]==i && !(closed&&n==1))continue;
   __int128 df=(__int128)a*a-(__int128)b*b;
   I diff=1;if(a>0&&b>0){if(df==0 || df>d || df< -d)continue;diff=(I)df;if(d%diff)continue;}
   options[i].push_back(j);reverse[j].push_back(i);w[i][j]=a>0&&b>0?d/diff:0;
  }if(options[i].empty())return false;}
  for(int j=0;j<n;j++)if(reverse[j].empty())return false;
  for(int i=0;i<n;i++)if(!augment(i,i))return false;
  return true;
 }
 bool cycle(int i,int j){
  for(int q=next[j];q>=0;q=next[chosen[q]]){if(q==i)return true;if(chosen[q]<0)break;}
  return false;
 }
 bool record(){
  std::vector<int> wire;
  for(int a:entry){int v=a,steps=0;while(v>=0){if(++steps>n)return false;v=lower[chosen[v]];}wire.push_back(-1-v);}
  if(std::set<int>(wire.begin(),wire.end()).size()!=wire.size())return false;
  for(int k=0;k<entries;k++)if(required[k]>=0&&required[k]!=wire[k])return false;
  if(!found.insert(wire).second)return false;
  std::cout<<den;for(int j:chosen)std::cout<<' '<<j;std::cout<<std::endl;
  return int(found.size())>=limit;
 }
 bool dfs(int left,I cost){
  if(--remaining<0)return false;
  if(left==0)return cost==0&&record();
  int best=n+1,idx=-1;bool byrow=true;I lo=0,hi=0;
  for(int i=0;i<n;i++)if(chosen[i]<0){
   I minv=den,maxv=-den;int count=0;
   for(int j:options[i])if(!used[j]){count++;minv=std::min(minv,w[i][j]);maxv=std::max(maxv,w[i][j]);}
   if(!count)return false;if(count<best){best=count;idx=i;byrow=true;}lo+=minv;hi+=maxv;
  }
  if(cost+lo>0||cost+hi<0)return false;
  for(int j=0;j<n;j++)if(!used[j]){int count=0;for(int i:reverse[j])count+=chosen[i]<0;
   if(!count)return false;if(count<best){best=count;idx=j;byrow=false;}}
  std::vector<int>choices;
  if(byrow){for(int j:options[idx])if(!used[j])choices.push_back(j);}
  else {for(int i:reverse[idx])if(chosen[i]<0)choices.push_back(i);}
  std::shuffle(choices.begin(),choices.end(),gen);
  for(int q:choices){int i=byrow?idx:q,j=byrow?q:idx;
   if(!(closed&&left==1)&&cycle(i,j))continue;
   chosen[i]=j;used[j]=1;if(dfs(left-1,cost+w[i][j]))return true;
   chosen[i]=-1;used[j]=0;if(remaining<0)break;}
  return false;
 }
 void search(){
  std::vector<I>ds={1};
  for(auto [p,maxpow]:std::vector<std::pair<int,int>>{{2,8},{3,5},{5,3},{7,2},{11,1},{13,1},{17,1},{19,1},{23,1},{29,1},{31,1}}){
   auto len=ds.size();I mul=1;for(int k=1;k<=maxpow;k++){
    mul*=p;for(size_t j=0;j<len;j++)if(ds[j]*mul<=600000000)ds.push_back(ds[j]*mul);
   }
  }
  std::sort(ds.begin(),ds.end());
  if(seed!=1)for(size_t i=0;i<ds.size();i+=128)std::shuffle(ds.begin()+i,ds.begin()+std::min(ds.size(),i+128),gen);
  for(I d:ds)if(setup(d)){feasible++;remaining=budget;
   if(dfs(n,0)||feasible>=max_denoms)break;}
 }
};
int main(){Search s;s.read();s.search();std::cerr<<"tested "<<s.feasible<<" feasible common denominators"<<std::endl;}
