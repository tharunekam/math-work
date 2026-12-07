#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using Row=vector<int>;
int col[66][66],small[196][2];
vector<array<int,2>> named;
struct Choice {array<Row,5> take;array<int,5> n{};Row columns;};
struct Frame {
 array<Row,3> singles;
 array<vector<Choice>,5> options;
 array<Row,5> doubles;
 int used[196]{};
 unsigned long long branch=0,anchors=0,fillNodes=0,cliqueNodes=0;
 vector<Row> selected,witness;
 void match(int layer,Row left,Choice start){
  if(left.empty()){
    for(const Row&r:start.take)for(int j=0;j<int(r.size());j++)for(int i=0;i<j;i++){
      int c=col[r[i]][r[j]];
      if(used[c]||find(start.columns.begin(),start.columns.end(),c)!=start.columns.end())return;
      start.columns.push_back(c);
    }
    options[layer].push_back(start);return;
  }
  for(int j=1;j<int(left.size());j++){int a=left[0],b=left[j],dist=(b-a+11)%11;if(dist>5){dist=11-dist;swap(a,b);}
    Choice s=start;s.take[dist-1].push_back(11*layer+b);s.n[dist-1]++;
    Row next;for(int i=1;i<int(left.size());i++)if(i!=j)next.push_back(left[i]);match(layer,next,s);}
 }
 void init(array<int,5>a,array<int,5>b){
  for(int z=0;z<3;z++){singles[z].push_back(55);for(int i=0;i<5;i++)singles[z].push_back(11*i+(z==0?0:z==1?a[i]:b[i]));
    for(int i=0;i<6;i++)for(int j=0;j<i;j++){int c=col[singles[z][i]][singles[z][j]];assert(!used[c]);used[c]=1;}}
  for(int i=0;i<5;i++){Row free;for(int x=0;x<11;x++)if(x!=0&&x!=a[i]&&x!=b[i])free.push_back(x);assert(free.size()==8);match(i,free,{});}
 }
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
 bool build(int layer){
  branch++;if(layer==5){anchors++;array<bool,196> open{};int n=0;for(int c=1;c<=195;c++)if(!used[c]&&small[c][0]<55&&small[c][1]<55){open[c]=true;n++;}assert(n==75);
    if(!fill(0,open))return false;for(int i=0;i<5;i++){Row q={55,56+i};q.insert(q.end(),doubles[i].begin(),doubles[i].end());witness.push_back(q);}for(const auto&q:singles)witness.push_back(q);return true;
  }
  for(const Choice&v:options[layer]){bool ok=true;
    for(int i=0;i<5;i++){int n=doubles[i].size()+v.n[i];if(n>4||(layer==4&&n!=4)){ok=false;break;}}if(!ok)continue;
    int es[32],n=0;for(int c:v.columns)es[n++]=c;
    for(int i=0;i<5;i++)for(int a:v.take[i])for(int b:doubles[i])es[n++]=col[a][b];
    for(int i=0;i<n;i++){if(used[es[i]]){for(int j=0;j<i;j++)used[es[j]]=0;ok=false;break;}used[es[i]]=1;}if(!ok)continue;
    for(int i=0;i<5;i++)doubles[i].insert(doubles[i].end(),v.take[i].begin(),v.take[i].end());
    bool hit=build(layer+1);
    for(int i=0;i<5;i++)doubles[i].resize(doubles[i].size()-v.n[i]);
    for(int i=0;i<n;i++)used[es[i]]=0;if(hit)return true;
  }return false;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 1;ifstream rows(argv[1]);ofstream output(argv[2],ios::app);int lo=stoi(argv[3]),hi=stoi(argv[4]);int c=0;
 for(int i=0;i<66;i++)for(int j=0;j<i;j++)if(!col[i][j]){c++;small[c][0]=i;small[c][1]=j;for(int t=0;t<11;t++){int x=11*(i/11)+(i%11+t)%11,y=11*(j/11)+(j%11+t)%11;assert(!col[x][y]);col[x][y]=col[y][x]=c;}}assert(c==195);
 for(int id=0;id<hi;id++){array<int,5>a,b;for(int&x:a)rows>>x;for(int&x:b)rows>>x;if(!rows)return 2;if(id<lo)continue;Frame f;f.init(a,b);bool hit=f.build(0);
  output<<id<<" "<<f.branch<<" "<<f.anchors<<" "<<f.fillNodes<<" "<<f.cliqueNodes<<" "<<hit<<"\n";if(hit){for(auto&q:f.witness){for(int x:q)output<<x<<" ";output<<"\n";}output.flush();return 0;}output.flush();
 }
}
