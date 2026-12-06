// Join every maximal independent set of a graph of 1..3 marked edges on ten vertices.
// The nonmarked colours 0..3 may be consistently permuted. Input: kept four-colour models.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Word=unsigned __int128;
struct WordHash { std::size_t operator()(Word n) const noexcept { return std::uint64_t(n) ^ (std::uint64_t(n>>64)*0x9e3779b185ebca87ULL); } };
using Edge=std::pair<int,int>;
using Matrix=std::array<std::array<int,10>,10>;
using Rows=std::array<std::vector<Matrix>,11>;
static int indexOf(int x,int y){if(y<x)std::swap(x,y);return x*(19-x)/2+y-x-1;}
static std::vector<Edge> pairsOf(int mask){
 std::vector<Edge> ans;
 for(int x=0;x<10;x++)for(int y=x+1;y<10;y++)if(mask>>x&mask>>y&1)ans.emplace_back(x,y);
 return ans;
}
struct Stage{
 int mask;std::vector<int> prior,newCols;
 std::unordered_map<Word,std::vector<Word>,WordHash> table;
};
std::vector<std::string> shortExcluded;
std::unordered_set<Word,WordHash> sixAllowed;
std::vector<std::array<int,15>> sixColumns;
struct Join{
 std::set<Word> smallForbidden;
 unsigned long long circleCuts=0,patternCuts=0,checked=0;
 std::vector<Stage> stages;std::array<int,45> colour{};
 std::array<unsigned long long,105> visits{};
 unsigned long long terminal=0,bad=0,all3=0; std::ofstream badWords;
 std::set<std::array<int,5>> profiles;
 bool disjointCircles() const {
  for(int a=0;a<10;a++)for(int b=a+1;b<10;b++){
   int counts[25]={};
   for(int x=0;x<10;x++)if(x!=a&&x!=b){
    int c=colour[indexOf(a,x)],d=colour[indexOf(b,x)];
    if(c>=0&&d>=0&&++counts[5*c+d]>=3)return false;
   }
  }
  return true;
 }
 bool sixValid() const {
  for(const auto& cols:sixColumns){
   int names[5]={-1,-1,-1,-1,-1},named=0;Word code=0;bool check=true;
   for(int index:cols){
    int v=colour[index];if(v<0){check=false;break;}if(names[v]<0)names[v]=named++;
    if(named==5){check=false;break;}code=4*code+names[v];
   }
   if(check&&!sixAllowed.count(code))return false;
  }
  return true;
 }
 bool smallValid() const {
  for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++)for(int d=c+1;d<10;d++)for(int e=d+1;e<10;e++){
   int sites[5]={a,b,c,d,e},named[5]={-1,-1,-1,-1,-1},used=0;Word code=0;
   bool full=true;
   for(int i=0;i<5&&full;i++)for(int j=i+1;j<5;j++){
    int v=colour[indexOf(sites[i],sites[j])];
    if(v<0){full=false;break;}
    if(named[v]<0)named[v]=used++;
    code=code*5+named[v];
   }
   if(full&&smallForbidden.count(code))return false;
  }
  return true;
 }
 static Word append(Word x,int c){return x*4+c;}
 void build(const Rows& rows,std::vector<Edge> sparse){
  for(const std::string& pattern:shortExcluded){
   Matrix mat{};int t=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)mat[i][j]=mat[j][i]=pattern[t++]-'0';
   std::array<int,5> p{0,1,2,3,4};do{
    int name[5]={-1,-1,-1,-1,-1},used=0;Word code=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){int v=mat[p[i]][p[j]];if(name[v]<0)name[v]=used++;code=code*5+name[v];}
    smallForbidden.insert(code);
   }while(std::next_permutation(p.begin(),p.end()));
  }
  colour.fill(-1);std::set<int> seen;
  for(auto [i,j]:sparse){int k=indexOf(i,j);colour[k]=4;seen.insert(k);}
  std::set<int> independent;
  for(int mask=0;mask<1024;mask++){
   bool ok=true;for(auto [i,j]:sparse)if(mask>>i&mask>>j&1)ok=false;
   if(ok)independent.insert(mask);
  }
  std::set<int> maximal;
  for(int m:independent){bool ok=true;for(int i=0;i<10;i++)if(!(m>>i&1)&&independent.count(m|1<<i))ok=false;if(ok)maximal.insert(m);}
  while(!maximal.empty()){
   int best=-1;std::array<int,3> score{-100,-100,-100};
   for(int m:maximal){int shared=0;auto pairs=pairsOf(m);for(auto [i,j]:pairs)if(seen.count(indexOf(i,j)))shared++;
    int fresh=int(pairs.size())-shared;
    std::array<int,3> s=stages.empty()?std::array<int,3>{int(pairs.size()),0,0}:std::array<int,3>{fresh==0?1:0,shared,-fresh};
    if(best<0||score<s){best=m;score=s;}}
   maximal.erase(best);Stage st;st.mask=best;
   std::vector<int> verts;for(int i=0;i<10;i++)if((best>>i)&1)verts.push_back(i);
   std::vector<int> isolates;
   for(size_t a=0;a<verts.size();a++){bool isolated=true;for(auto [x,y]:sparse)if(x==verts[a]||y==verts[a])isolated=false;if(isolated)isolates.push_back(int(a));}
   std::set<std::vector<int>> rootActions;
   if(stages.empty()){
    std::vector<int> marked;for(int i=0;i<10;i++)if(std::any_of(sparse.begin(),sparse.end(),[&](Edge e){return e.first==i||e.second==i;}))marked.push_back(i);
    auto perm=marked;do{
     int rel[10];for(int i=0;i<10;i++)rel[i]=i;for(size_t i=0;i<marked.size();i++)rel[marked[i]]=perm[i];
     bool ok=true;for(auto [i,j]:sparse)if(std::none_of(sparse.begin(),sparse.end(),[&](Edge e){return indexOf(e.first,e.second)==indexOf(rel[i],rel[j]);}))ok=false;
     std::vector<int> act;for(int i:verts){auto it=std::find(verts.begin(),verts.end(),rel[i]);if(it==verts.end())ok=false;act.push_back(it-verts.begin());}
     if(ok)rootActions.insert(act);
    }while(std::next_permutation(perm.begin(),perm.end()));
   }
   int n=verts.size();if(n<4||n>9||rows[n].empty())throw std::runtime_error("missing four-colour templates");
   std::vector<Edge> old,extra;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int i=indexOf(verts[a],verts[b]);if(seen.count(i)){old.emplace_back(a,b);st.prior.push_back(i);}else{extra.emplace_back(a,b);st.newCols.push_back(i);}}
   std::vector<int> p(n);for(int i=0;i<n;i++)p[i]=i;
   std::unordered_set<Word,WordHash> codes;
   for(const auto& M:rows[n]){do{
    if(stages.empty()){
     bool ordered=true;for(size_t z=1;z<isolates.size();z++)if(p[isolates[z-1]]>p[isolates[z]])ordered=false;
     if(!ordered)continue;
     for(const auto& act:rootActions){
      bool less=false;for(int a=0;a<n;a++)if(p[act[a]]!=p[a]){less=p[act[a]]<p[a];break;}
      if(less){ordered=false;break;}
     }
     if(!ordered)continue;
    }
    int names[4]={-1,-1,-1,-1},used=0;Word a=0,b=0;
    auto read=[&](Edge e){int c=M[p[e.first]][p[e.second]];if(names[c]<0)names[c]=used++;return names[c];};
    for(Edge e:old)a=append(a,read(e));for(Edge e:extra)b=append(b,read(e));
    Word code=(a<<(2*extra.size()))|b;
    if(codes.insert(code).second)st.table[a].push_back(b);
   }while(std::next_permutation(p.begin(),p.end()));}
   for(int i:st.newCols)seen.insert(i);
   stages.push_back(std::move(st));
  }
  if(seen.size()!=45)throw std::runtime_error("not every nonsparse edge covered");
 }
 void walk(int d){
  ++visits[d];
  int current[5]={0,0,0,0,0},remaining=0;
  for(int c:colour){if(c<0)++remaining;else ++current[c];}
  bool viable=false;
  for(int low=0;low<4;low++){
   int need=0;for(int c=0;c<4;c++)need+=std::max(0,(c==low?1:11)-current[c]);
   if(need<=remaining)viable=true;
  }
  if(!viable)return; ++checked;if(!disjointCircles()){++circleCuts;return;} if(!smallValid()||!sixValid()){++patternCuts;return;}
  if(d==int(stages.size())){
   std::array<int,5> hist{};for(int c:colour){if(c<0)throw std::runtime_error("unset edge");++hist[c];}
   ++terminal;int heavy=0;for(int c=0;c<4;c++)if(hist[c]>=11)heavy++;
   if(heavy>=3&&*std::min_element(hist.begin(),hist.end())>0){++bad;profiles.insert(hist);if(badWords.is_open()){for(int c:colour)badWords<<c;badWords<<'\n';}}
   if(heavy>=3)++all3;
   return;
  }
  auto& st=stages[d];int norm[4]={-1,-1,-1,-1};std::array<int,4> inv{};
  int used=0;Word key=0;
  for(int a:st.prior){int c=colour[a];if(c<0||c>=4)throw std::runtime_error("invalid overlap");if(norm[c]<0){norm[c]=used;inv[used++]=c;}key=append(key,norm[c]);}
  auto it=st.table.find(key);if(it==st.table.end())return;
  int l=used;for(int c=0;c<4;c++)if(norm[c]<0)inv[l++]=c;
  for(Word b:it->second){
   int missing=0;Word temp=b;for(size_t i=0;i<st.newCols.size();i++){missing=std::max(missing,int(temp%4)+1-used);temp/=4;}
   auto choices=inv;
   do{
    temp=b;for(auto x=st.newCols.rbegin();x!=st.newCols.rend();++x){colour[*x]=choices[temp%4];temp/=4;}
    walk(d+1);
    if(!d||!missing)break;
    std::reverse(choices.begin()+used+missing,choices.end());
   }while(std::next_permutation(choices.begin()+used,choices.end()));
  }
  for(int a:st.newCols)colour[a]=-1;
 }
};
int main(int argc,char** argv){
 if(argc<2)return 2;Rows rows;std::ifstream in(argv[1]);int n;std::string text;
 while(in>>n>>text){if(n<4||n>9)continue;Matrix m{};int t=0,hi=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int c=text.at(t++)-'0';m[i][j]=m[j][i]=c;hi=std::max(c,hi);}if(hi<4)rows[n].push_back(m);}
 for(int s=4;s<=9;s++)std::cerr<<"models "<<s<<" "<<rows[s].size()<<"\n";
 for(int mask=0;mask<1024;mask++)if(__builtin_popcount(unsigned(mask))==6){
  std::array<int,15> cols{};int k=0;for(auto [a,b]:pairsOf(mask))cols[k++]=indexOf(a,b);sixColumns.push_back(cols);
 }
 for(const auto& m:rows[6]){
  std::array<int,6> p{0,1,2,3,4,5};do{
   int names[4]={-1,-1,-1,-1};int used=0;Word code=0;
   for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){int v=m[p[a]][p[b]];if(names[v]<0)names[v]=used++;code=4*code+names[v];}
   sixAllowed.insert(code);
  }while(std::next_permutation(p.begin(),p.end()));
 }
 std::vector<std::vector<Edge>> graphs={{{0,1}},{{0,1},{1,2}},{{0,1},{2,3}},{{0,1},{0,2},{0,3}},{{0,1},{1,2},{2,3}},{{0,1},{1,2},{0,2}},{{0,1},{1,2},{3,4}},{{0,1},{2,3},{4,5}}};
 if(argc<6)return 2;
 std::ifstream atlas(argv[2]),obstructions(argv[5]);if(!atlas||!obstructions)return 3;
 graphs.clear();int size,pos;while(atlas>>size){std::vector<Edge> graph;for(int i=0;i<size;i++){atlas>>pos;graph.emplace_back(pos/10,pos%10);}graphs.push_back(graph);}
 std::string shortWord;while(obstructions>>shortWord)shortExcluded.push_back(shortWord);
 int lo=std::stoi(argv[3]),hi=std::min(int(graphs.size()),std::stoi(argv[4]));
 for(int g=lo;g<hi;g++){Join j;if(argc>6)j.badWords.open(std::string(argv[6])+std::to_string(g)+".txt");j.build(rows,graphs[g]);j.walk(0);std::cout<<"graph "<<g<<" terminal "<<j.terminal<<" bad "<<j.bad<<" viable "<<j.checked<<" circleCuts "<<j.circleCuts<<" smallCuts "<<j.patternCuts<<" all3 "<<j.all3<<" visits";for(size_t i=0;i<=j.stages.size();i++)std::cout<<" "<<j.visits[i];std::cout<<" profiles";for(auto h:j.profiles){std::cout<<" (";for(int v:h)std::cout<<" "<<v;std::cout<<")";}std::cout<<std::endl;}
}
