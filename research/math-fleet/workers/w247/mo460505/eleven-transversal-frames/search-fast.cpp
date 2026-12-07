#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Row=vector<int>;
int col[66][66],small[196][2];
struct Bits{
 uint64_t lo=0,hi=0;
 void put(int i){if(i<64)lo|=1ull<<i;else hi|=1ull<<(i-64);}
 bool empty()const{return !lo&&!hi;}
 bool has(int i)const{return i<64?(lo>>i&1):(hi>>(i-64)&1);}
 Bits operator&(Bits x)const{return{lo&x.lo,hi&x.hi};}
 int take(){if(lo){int i=__builtin_ctzll(lo);lo&=lo-1;return i;}int i=__builtin_ctzll(hi);hi&=hi-1;return 64+i;}
};
struct Choice {array<Row,5> x;array<int,5> count{};};
struct Layer{int a=0,b=0;vector<Choice> rows;map<int,Bits> byCounts;Bits all;};
Layer types[121];vector<Bits> compat[121][121];
int key(const array<int,5>&x){int k=0;for(int v:x)k=5*k+v;return k;}
int d11(int x,int y){return (y-x+11)%11;}
void match(Layer&l,Row v,Choice q){
 if(v.empty()){
   int used=0;for(auto&points:q.x)for(int i=0;i<int(points.size());i++)for(int j=0;j<i;j++){int d=abs(points[i]-points[j]);d=min(d,11-d);if(used&(1<<d))return;used|=1<<d;}
   int i=l.rows.size();l.rows.push_back(q);l.byCounts[key(q.count)].put(i);l.all.put(i);return;
 }
 for(int j=1;j<int(v.size());j++){
   int u=v[0],w=v[j],d=d11(u,w);if(d>5){d=11-d;swap(u,w);}
   Choice next=q;next.x[d-1].push_back(w);next.count[d-1]++;Row left;
   for(int i=1;i<int(v.size());i++)if(i!=j)left.push_back(v[i]);match(l,left,next);
 }
}
void prepare(int x,int y){
 if(!compat[x][y].empty())return;const auto&a=types[x];const auto&b=types[y];
 const int occupied=1|(1<<d11(a.a,b.a))|(1<<d11(a.b,b.b));
 auto&out=compat[x][y];out.resize(a.rows.size());
 for(int i=0;i<int(a.rows.size());i++)for(int j=0;j<int(b.rows.size());j++){
   int seen=occupied;bool ok=true;
   for(int k=0;k<5&&ok;k++)for(int u:a.rows[i].x[k])for(int v:b.rows[j].x[k]){
     int bit=1<<d11(u,v);if(seen&bit){ok=false;break;}seen|=bit;
   }if(ok)out[i].put(j);
 }
}
struct Frame{
 array<int,5> typesId,selection,remaining{4,4,4,4,4};array<Row,3> singles;
 vector<Row> selected,witness;unsigned long long branch=0,anchors=0,fillNodes=0,cliqueNodes=0;
 bool fill(int depth,array<bool,196>&open){
  fillNodes++;if(depth==5){witness=selected;return true;}
  Row best;int column=-1;
  for(int c=1;c<=195;c++)if(open[c]){int x=small[c][0],y=small[c][1];Row next;
    for(int z=0;z<55;z++){int v=col[x][z],w=col[y][z];if(v!=w&&v!=c&&w!=c&&open[v]&&open[w])next.push_back(z);}
    if(next.size()<4)return false;
    if(column<0||next.size()<best.size()){column=c;best.swap(next);}
  }
  assert(column>0);Row r={small[column][0],small[column][1]};open[column]=false;
  bool hit=extend(depth,r,best,open);open[column]=true;return hit;
 }
 bool extend(int depth,Row&r,const Row&dom,array<bool,196>&open){
  cliqueNodes++;
  if(r.size()==6){selected.push_back(r);bool hit=fill(depth+1,open);selected.pop_back();return hit;}
  for(int j=0;j<=int(dom.size())-int(6-r.size());j++){
    int z=dom[j],es[6],n=0;bool ok=true;for(int u:r){int c=col[u][z];if(!open[c]||find(es,es+n,c)!=es+n){ok=false;break;}es[n++]=c;}if(!ok)continue;
    for(int i=0;i<n;i++)open[es[i]]=false;Row next;for(int i=j+1;i<int(dom.size());i++)if(open[col[z][dom[i]]])next.push_back(dom[i]);
    r.push_back(z);bool hit=extend(depth,r,next,open);r.pop_back();for(int i=0;i<n;i++)open[es[i]]=true;if(hit)return true;
  }return false;
 }

 void init(const array<int,5>&a,const array<int,5>&b){for(int k=0;k<3;k++)singles[k]={55};
   for(int r=0;r<5;r++){typesId[r]=11*a[r]+b[r];singles[0].push_back(11*r);singles[1].push_back(11*r+a[r]);singles[2].push_back(11*r+b[r]);
     for(int i=0;i<r;i++)prepare(typesId[i],typesId[r]);}
 }
 bool finalStage(){anchors++;array<Row,5>dbl;for(int i=0;i<5;i++)dbl[i]={55,56+i};
   for(int r=0;r<5;r++){const auto&c=types[typesId[r]].rows[selection[r]];for(int j=0;j<5;j++)for(int x:c.x[j])dbl[j].push_back(11*r+x);}
   array<bool,196>open{};for(int c=1;c<=195;c++)open[c]=small[c][0]<55&&small[c][1]<55;
   auto remove=[&](const Row& b){for(int i=0;i<6;i++)if(b[i]<55)for(int j=0;j<i;j++)if(b[j]<55){int c=col[b[i]][b[j]];assert(open[c]);open[c]=false;}};
   for(const auto&q:singles)remove(q);for(const auto&q:dbl)remove(q);
   if(!fill(0,open))return false;for(const auto&q:dbl)witness.push_back(q);for(const auto&q:singles)witness.push_back(q);return true;
 }
 bool pick(int r,array<Bits,5> candidates){branch++;const auto&pool=types[typesId[r]];Bits v=candidates[r];
   if(r==4){auto it=pool.byCounts.find(key(remaining));if(it==pool.byCounts.end())return false;v=v&it->second;while(!v.empty()){selection[4]=v.take();if(finalStage())return true;}return false;}
   while(!v.empty()){int n=v.take();const auto&z=pool.rows[n];bool ok=true;
     for(int i=0;i<5;i++)if(remaining[i]<z.count[i])ok=false;if(!ok)continue;
     auto next=candidates;for(int j=r+1;j<5;j++){next[j]=next[j]&compat[typesId[r]][typesId[j]][n];if(next[j].empty()){ok=false;break;}}if(!ok)continue;
     for(int i=0;i<5;i++)remaining[i]-=z.count[i];selection[r]=n;bool hit=pick(r+1,next);for(int i=0;i<5;i++)remaining[i]+=z.count[i];if(hit)return true;
   }return false;
 }
 bool run(){array<Bits,5> c;for(int j=0;j<5;j++)c[j]=types[typesId[j]].all;return pick(0,c);}
};
int main(int argc,char**argv){
 if(argc!=5)return 1;ifstream rows(argv[1]);ofstream output(argv[2],ios::app);int lo=stoi(argv[3]),hi=stoi(argv[4]);int c=0;
 for(int i=0;i<66;i++)for(int j=0;j<i;j++)if(!col[i][j]){c++;small[c][0]=i;small[c][1]=j;for(int t=0;t<11;t++){int x=11*(i/11)+(i%11+t)%11,y=11*(j/11)+(j%11+t)%11;assert(!col[x][y]);col[x][y]=col[y][x]=c;}}assert(c==195);
 for(int a=1;a<11;a++)for(int b=1;b<11;b++)if(a!=b){Layer&l=types[11*a+b];l.a=a;l.b=b;Row rest;for(int i=1;i<11;i++)if(i!=a&&i!=b)rest.push_back(i);match(l,rest,{});}
 for(int id=0;id<hi;id++){array<int,5>a,b;for(int&x:a)rows>>x;for(int&x:b)rows>>x;if(!rows)return 2;if(id<lo)continue;Frame f;f.init(a,b);bool hit=f.run();
  output<<id<<" "<<f.branch<<" "<<f.anchors<<" "<<f.fillNodes<<" "<<f.cliqueNodes<<" "<<hit<<"\n";
  if(hit){for(const auto&q:f.witness){for(int x:q)output<<x<<" ";output<<"\n";}output.flush();return 0;}output.flush();
 }
}
