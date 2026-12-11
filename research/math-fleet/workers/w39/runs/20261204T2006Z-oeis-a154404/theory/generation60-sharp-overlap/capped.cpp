#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using V=std::vector<int>;using H=std::array<int,10>;
void gen(std::set<V>&s,V&v,int d,int a,int e,int lo,int budget){
 if(int(v.size())==d){int sum=0,div=0;for(int x:v){sum+=x;div+=x/4;}if(sum-4*std::min(a,div)<=e){V w=v;for(int&x:w)x=std::min(9,x);s.insert(w);}return;}
 for(int x=lo;x<=budget/(d-int(v.size()));x++){v.push_back(x);gen(s,v,d,a,e,x,budget-x);v.pop_back();}
}
std::vector<V> profiles(int d,int a,int e){std::set<V>s;V v;gen(s,v,d,a,e,0,4*a+e);std::vector<V>p(s.begin(),s.end()),r;std::sort(p.begin(),p.end(),[](const V&x,const V&y){auto sx=std::accumulate(x.begin(),x.end(),0),sy=std::accumulate(y.begin(),y.end(),0);return sx!=sy?sx>sy:x>y;});for(const auto&x:p){bool dominated=false;for(const auto&y:r){bool yes=true;for(int i=0;i<d;i++)if(x[i]>y[i]){yes=false;break;}if(yes){dominated=true;break;}}if(!dominated)r.push_back(x);}std::sort(r.begin(),r.end());std::cout<<"profiles "<<d<<' '<<s.size()<<' '<<r.size()<<'\n';return r;}
H hist(const V&x,const V&y){H h{};for(int a:x)for(int b:y)h[std::min(9,a+b)]++;return h;}
H freq(const V&v){H h{};for(int x:v)h[x]++;return h;}
struct Score{int base,linear,capped;};
Score score(const H&pairs,const H&leaf,int budget,int mask=7){int base=0,linear=0;std::array<int,73> count{};for(int s=0;s<9;s++)if(pairs[s]){int m[3]{};for(int t=0;s+t<9;t++){int k=(12-s-t)/4;assert(k>=1&&k<=3);if(!(mask&(1<<(k-1))))continue;base+=pairs[s]*leaf[t];for(int j=0;j<k;j++)m[j]+=leaf[t]*(6/k);}linear=std::max(linear,m[0]);for(int j=0;j<3;j++){assert(m[j]>=0&&m[j]<=72);count[m[j]]+=pairs[s];}}int cap=0;for(int v=72;v>0&&budget;v--){int take=std::min(budget,count[v]);cap+=take*v;budget-=take;}return {base,linear,cap};}
int main(){
 auto p=profiles(6,4,6),q=profiles(10,4,7),r=profiles(12,5,6);assert(p.size()==103&&q.size()==197&&r.size()==183);
 std::vector<H>hp,hq,hr;for(auto&v:p)hp.push_back(freq(v));for(auto&v:q)hq.push_back(freq(v));for(auto&v:r)hr.push_back(freq(v));
 std::vector<H>ab(p.size()*q.size()),ac(p.size()*r.size()),bc(q.size()*r.size());
 for(size_t i=0;i<p.size();i++)for(size_t j=0;j<q.size();j++)ab[i*q.size()+j]=hist(p[i],q[j]);
 for(size_t i=0;i<p.size();i++)for(size_t k=0;k<r.size();k++)ac[i*r.size()+k]=hist(p[i],r[k]);
 for(size_t j=0;j<q.size();j++)for(size_t k=0;k<r.size();k++)bc[j*r.size()+k]=hist(q[j],r[k]);
 int old=720,capped=720,best=720,strict=0,strict2=0;long long checks=0;std::ofstream out("primary.bin",std::ios::binary), near("near.tsv");
 for(size_t i=0;i<p.size();i++)for(size_t j=0;j<q.size();j++)for(size_t k=0;k<r.size();k++){
  auto ha=ab[i*q.size()+j],hb=ac[i*r.size()+k],hc=bc[j*r.size()+k];
  auto a=score(ha,hr[k],5),b=score(hb,hq[j],2),c=score(hc,hp[i],6);assert(a.base==b.base&&b.base==c.base);
  int prior=a.base-(5*a.linear+2*b.linear+6*c.linear+12)/6;
  int cur=a.base-(a.capped+b.capped+c.capped+12)/6, improved=cur;assert(cur>=prior);
  for(int mask=1;mask<7;mask++){
   auto x=score(ha,hr[k],5,mask),y=score(hb,hq[j],2,mask),z=score(hc,hp[i],6,mask);assert(x.base==y.base&&y.base==z.base);
   improved=std::max(improved,x.base-(x.capped+y.capped+z.capped+12)/6);
  }
  if(improved<204){near<<prior<<' '<<cur<<' '<<improved;for(auto &v:{p[i],q[j],r[k]})for(int x:v)near<<' '<<x;near<<'\n';}
  old=std::min(old,prior);capped=std::min(capped,cur);best=std::min(best,improved);strict+=cur>prior;strict2+=improved>cur;checks++;
  for(int v:{prior,cur,improved}){out.put(char(v&255));out.put(char(v>>8));}
 }
 out.close();assert(out.good());std::cout<<"checks "<<checks<<" previous "<<old<<" capped "<<capped<<" masked "<<best<<" strict "<<strict<<" strict2 "<<strict2<<'\n';assert(old==194&&capped==197);
}
