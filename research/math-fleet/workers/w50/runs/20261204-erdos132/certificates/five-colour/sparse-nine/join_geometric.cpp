// Join every maximal independent set of a graph of 1..3 marked edges on nine vertices.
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
using Word=std::uint64_t;
using Edge=std::pair<int,int>;
using Matrix=std::array<std::array<int,9>,9>;
using Rows=std::array<std::vector<Matrix>,10>;
static int indexOf(int x,int y){if(y<x)std::swap(x,y);return x*(17-x)/2+y-x-1;}
static std::vector<Edge> pairsOf(int mask){
 std::vector<Edge> ans;
 for(int x=0;x<9;x++)for(int y=x+1;y<9;y++)if(mask>>x&mask>>y&1)ans.emplace_back(x,y);
 return ans;
}
struct Stage{
 int mask;std::vector<int> prior,newCols;
 std::unordered_map<Word,std::vector<Word>> table;
};
struct Join{
 std::set<Word> smallForbidden;
 unsigned long long circleCuts=0,patternCuts=0,checked=0;
 std::vector<Stage> stages;std::array<int,36> colour{};
 std::array<unsigned long long,12> visits{};
 unsigned long long terminal=0,bad=0,all3=0; std::ofstream badWords;
 std::set<std::array<int,5>> profiles;
 bool disjointCircles() const {
  for(int a=0;a<9;a++)for(int b=a+1;b<9;b++){
   int counts[25]={};
   for(int x=0;x<9;x++)if(x!=a&&x!=b){
    int c=colour[indexOf(a,x)],d=colour[indexOf(b,x)];
    if(c>=0&&d>=0&&++counts[5*c+d]>=3)return false;
   }
  }
  return true;
 }
 bool smallValid() const {
  for(int a=0;a<9;a++)for(int b=a+1;b<9;b++)for(int c=b+1;c<9;c++)for(int d=c+1;d<9;d++)for(int e=d+1;e<9;e++){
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
  for(std::string pattern:{std::string("0012313323"),std::string("0112221322")}){
   Matrix mat{};int t=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)mat[i][j]=mat[j][i]=pattern[t++]-'0';
   std::array<int,5> p{0,1,2,3,4};do{
    int name[4]={-1,-1,-1,-1},used=0;Word code=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){int v=mat[p[i]][p[j]];if(name[v]<0)name[v]=used++;code=code*5+name[v];}
    smallForbidden.insert(code);
   }while(std::next_permutation(p.begin(),p.end()));
  }
  colour.fill(-1);std::set<int> seen;
  for(auto [i,j]:sparse){int k=indexOf(i,j);colour[k]=4;seen.insert(k);}
  std::set<int> independent;
  for(int mask=0;mask<512;mask++){
   bool ok=true;for(auto [i,j]:sparse)if(mask>>i&mask>>j&1)ok=false;
   if(ok)independent.insert(mask);
  }
  std::set<int> maximal;
  for(int m:independent){bool ok=true;for(int i=0;i<9;i++)if(!(m>>i&1)&&independent.count(m|1<<i))ok=false;if(ok)maximal.insert(m);}
  while(!maximal.empty()){
   int best=-1;std::array<int,3> score{-100,-100,-100};
   for(int m:maximal){int shared=0;auto pairs=pairsOf(m);for(auto [i,j]:pairs)if(seen.count(indexOf(i,j)))shared++;
    int fresh=int(pairs.size())-shared;
    std::array<int,3> s=stages.empty()?std::array<int,3>{int(pairs.size()),0,0}:std::array<int,3>{fresh==0?1:0,shared,-fresh};
    if(best<0||score<s){best=m;score=s;}}
   maximal.erase(best);Stage st;st.mask=best;
   std::vector<int> verts;for(int i=0;i<9;i++)if((best>>i)&1)verts.push_back(i);
   std::vector<int> isolates;
   for(size_t a=0;a<verts.size();a++){bool isolated=true;for(auto [x,y]:sparse)if(x==verts[a]||y==verts[a])isolated=false;if(isolated)isolates.push_back(int(a));}
   std::set<std::vector<int>> rootActions;
   if(stages.empty()){
    std::vector<int> marked;for(int i=0;i<9;i++)if(std::any_of(sparse.begin(),sparse.end(),[&](Edge e){return e.first==i||e.second==i;}))marked.push_back(i);
    auto perm=marked;do{
     int rel[9];for(int i=0;i<9;i++)rel[i]=i;for(size_t i=0;i<marked.size();i++)rel[marked[i]]=perm[i];
     bool ok=true;for(auto [i,j]:sparse)if(std::none_of(sparse.begin(),sparse.end(),[&](Edge e){return indexOf(e.first,e.second)==indexOf(rel[i],rel[j]);}))ok=false;
     std::vector<int> act;for(int i:verts){auto it=std::find(verts.begin(),verts.end(),rel[i]);if(it==verts.end())ok=false;act.push_back(it-verts.begin());}
     if(ok)rootActions.insert(act);
    }while(std::next_permutation(perm.begin(),perm.end()));
   }
   int n=verts.size();if(n<6||n>8||rows[n].empty())throw std::runtime_error("missing four-colour templates");
   std::vector<Edge> old,extra;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int i=indexOf(verts[a],verts[b]);if(seen.count(i)){old.emplace_back(a,b);st.prior.push_back(i);}else{extra.emplace_back(a,b);st.newCols.push_back(i);}}
   std::vector<int> p(n);for(int i=0;i<n;i++)p[i]=i;
   std::unordered_set<Word> codes;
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
  if(seen.size()!=36)throw std::runtime_error("not every nonsparse edge covered");
 }
 void walk(int d){
  ++visits[d];
  int current[5]={0,0,0,0,0},remaining=0;
  for(int c:colour){if(c<0)++remaining;else ++current[c];}
  bool viable=false;
  for(int low=0;low<4;low++){
   int need=0;for(int c=0;c<4;c++)need+=std::max(0,(c==low?1:10)-current[c]);
   if(need<=remaining)viable=true;
  }
  if(!viable)return; ++checked;if(!disjointCircles()){++circleCuts;return;} if(!smallValid()){++patternCuts;return;}
  if(d==int(stages.size())){
   std::array<int,5> hist{};for(int c:colour){if(c<0)throw std::runtime_error("unset edge");++hist[c];}
   ++terminal;int heavy=0;for(int c=0;c<4;c++)if(hist[c]>=10)heavy++;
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
 while(in>>n>>text){if(n<6||n>8)continue;Matrix m{};int t=0,hi=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int c=text.at(t++)-'0';m[i][j]=m[j][i]=c;hi=std::max(c,hi);}if(hi<4)rows[n].push_back(m);}
 for(int s=6;s<=8;s++)std::cerr<<"models "<<s<<" "<<rows[s].size()<<"\n";
 std::vector<std::vector<Edge>> graphs={{{0,1}},{{0,1},{1,2}},{{0,1},{2,3}},{{0,1},{0,2},{0,3}},{{0,1},{1,2},{2,3}},{{0,1},{1,2},{0,2}},{{0,1},{1,2},{3,4}},{{0,1},{2,3},{4,5}}};
 int lo=argc>2?std::stoi(argv[2]):0,hi=argc>3?std::stoi(argv[3]):8;
 for(int g=lo;g<hi;g++){Join j;if(argc>4)j.badWords.open(std::string(argv[4])+std::to_string(g)+".txt");j.build(rows,graphs[g]);j.walk(0);std::cout<<"graph "<<g<<" terminal "<<j.terminal<<" bad "<<j.bad<<" viable "<<j.checked<<" circleCuts "<<j.circleCuts<<" smallCuts "<<j.patternCuts<<" all3 "<<j.all3<<" visits";for(size_t i=0;i<=j.stages.size();i++)std::cout<<" "<<j.visits[i];std::cout<<" profiles";for(auto h:j.profiles){std::cout<<" (";for(int v:h)std::cout<<" "<<v;std::cout<<")";}std::cout<<std::endl;}
}
