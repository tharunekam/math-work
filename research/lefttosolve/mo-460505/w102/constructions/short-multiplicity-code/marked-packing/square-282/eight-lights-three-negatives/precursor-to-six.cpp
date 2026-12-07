#include "canonical-ten-geometry.hpp"
#include <sstream>
struct Totals{int roots=0;uint64_t allowed=0,rec=0,good=0;};
int main(int argc,char**argv){
 if(argc!=5)return 1;prepare();ifstream in("standard-ten.txt");map<pair<int,int>,Shape> original;int id,mask,n,s,d;
 while(in>>id>>mask>>n>>s>>d){Shape f;f.coords.resize(n);for(auto& b:f.blocks)for(auto& v:b)in>>v;for(auto& v:f.coords){in>>v;v=rep(v);}original[{id,mask}]=f;}
 ifstream raw(argv[1],ios::binary);ofstream out(argv[2]),meta(argv[3]);map<pair<int,int>,Totals> totals;
 int chosen=atoi(argv[4]);array<unsigned char,16> row;
 while(raw.read(reinterpret_cast<char*>(row.data()),16)){
  array<int,8> p;for(int i=0;i<8;i++)p[i]=row[2*i]+256*row[2*i+1];int m=p[0],sg=p[1];if(chosen>=0&&chosen!=m)continue;
  auto &t=totals[{m,sg}];++t.roots;Shape S=original.at({m,sg});int a=p[2],b=rep(quotient(a,p[3])),c=rep(quotient(b,rep(quotient(a,p[4]))));
  for(int& v:S.coords)v=rep(quotient(c,rep(quotient(b,rep(quotient(a,v))))));
  array<bool,N> bad{};if(!protected_points(S,bad))throw runtime_error("old coordinates are inconsistent");
  for(int x=1;x<2187;x++)if(x==rep(x)&&!bad[x]){
   ++t.allowed;vector<int> ng;for(int j=5;j<8;j++)ng.push_back(rep(quotient(x,p[j])));
   if(find(ng.begin(),ng.end(),0)!=ng.end()||set<int>(ng.begin(),ng.end()).size()!=3)continue;
   auto sec=secant(ng[0],ng[1]);if(ng[2]==sec[0]||ng[2]==sec[1])continue;
   ++t.rec;Shape T=S;for(int& v:T.coords)v=rep(quotient(x,v));
   bool ok=true;for(int v:ng){auto it=find(T.coords.begin(),T.coords.end(),v);if(it==T.coords.end())T.coords.push_back(v);else if(it-T.coords.begin()<12)ok=false;}if(!ok)continue;
   array<bool,N> scratch{};if(!protected_points(T,scratch))continue;++t.good;
   out<<m<<' '<<sg<<' '<<p[2]<<' '<<p[3]<<' '<<p[4]<<' '<<x;for(int v:ng)out<<' '<<v;for(int v:T.coords)out<<' '<<v;out<<'\n';
  }
 }
 if(!raw.eof())throw runtime_error("unread input");for(auto& [k,t]:totals)meta<<k.first<<' '<<k.second<<' '<<t.roots<<' '<<t.allowed<<' '<<t.rec<<' '<<t.good<<'\n';
}
