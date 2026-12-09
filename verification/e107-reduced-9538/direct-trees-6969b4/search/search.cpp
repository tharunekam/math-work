/* Guided chronological DPLL for exact 9,538-row signotope obstruction.
   Input: extraction by extract_inputs.mjs. Output: original-row resolution chains.
   Each decision unit is appended in root-to-leaf order after the fourteen word units. */
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=1925, B=9538, U=14, T=B+U;
struct Row{int a[3]{},size=0;};
struct Word{int i=0,w=0;array<int,U> units{};vector<int> hints;};
struct Candidate{int v;double score;};
vector<Row> rows(B);
array<vector<int>,2*N+2> occur;
array<int,N+1> vals{}, reasons{},freq{};
vector<int> trail; int top=0;
int budget,nodes,probeCount,probeWidth,maxDepth,variant;
vector<int> baseUnits,path; Word active;
void assign(int l,int r){vals[l/2]=l;reasons[l/2]=r;trail.push_back(l);}
void backtrack(int k){while((int)trail.size()>k){vals[trail.back()/2]=0;trail.pop_back();}top=k;}
int propagate(){
 while(top<(int)trail.size()){
  for(int id:occur[trail[top++]^1]){
   const auto &r=rows[id];int w=0;bool satisfied=false;
   for(int j=0;j<r.size;j++){int l=r.a[j],x=vals[l/2];if(x==l||(!x&&w)){satisfied=true;break;}if(!x)w=l;}
   if(satisfied)continue;
   if(!w)return id;
   assign(w,id);
  }
 }
 return -1;
}
string leaf(int id){
 vector<int> refs{id};array<bool,2*N+2> current{};
 for(int j=0;j<rows[id].size;j++)current[rows[id].a[j]]=true;
 for(auto it=trail.rbegin();it!=trail.rend();++it){
  int l=*it;
  if(!current[l^1])continue;
  current[l^1]=false;int r=reasons[l/2];refs.push_back(r);
  if(r<B){for(int k=0;k<rows[r].size;k++){int x=rows[r].a[k];if(x!=l)current[x]=true;}}
 }
 if(any_of(current.begin(),current.end(),[](bool x){return x;}))abort();
 ostringstream o;o<<"{\"parents\":[";for(int j=0;j<(int)refs.size();j++){if(j)o<<',';o<<refs[j];}o<<"]}";return o.str();
}
int probe(int l,int k,int depth){
 assign(l,T+depth);probeCount++;int c=propagate();int n=trail.size()-k;backtrack(k);return c==-1?n:-n;
}
vector<Candidate> ordered(int depth,int k){
 vector<int> candidates;
 array<bool,N+1> visited{};
 auto take=[&](int v){if(v<=0||vals[v]||visited[v])return;visited[v]=true;candidates.push_back(v);};
 int half=probeWidth*3/4;
 for(int v:active.hints){take(v);if((int)candidates.size()>=half)break;}
 // New variables in short unresolved constraints supplement the archived conflict-learned pivots.
 array<int,N+1> score{};
 for(const auto &r:rows){int xs[3],n=0;bool ok=false;
  for(int i=0;i<r.size;i++){int l=r.a[i],a=vals[l/2];if(l==a){ok=true;break;}if(!a)xs[n++]=l/2;}
  if(ok)continue;
  for(int i=0;i<n;i++)score[xs[i]]+=n==2?14:1;
 }
 array<int,N> vars{};iota(vars.begin(),vars.end(),1);
 int collect=min(N,probeWidth+half+4);
 partial_sort(vars.begin(),vars.begin()+collect,vars.end(),[&](int a,int b){return score[a]!=score[b]?score[a]>score[b]:a<b;});
 for(int v:vars){take(v);if((int)candidates.size()>=probeWidth)break;}
 vector<Candidate> ranked;
 for(int i=0;i<(int)candidates.size();i++){int v=candidates[i],x=probe(2*v,k,depth),y=probe(2*v+1,k,depth);
  double score=(x<0 && y<0)?1.e12:(x<0||y<0)?1.e9+max(x,y)*50-(-min(x,y))*0.01:double(min(x,y))*300+max(x,y);
  if(variant==1 && x>=0 && y>=0) score=double(x)*y;
  if(variant==2 && x>=0 && y>=0) score=double(min(x,y))*20+max(x,y)-i*35;
  if(variant==3 && x>=0 && y>=0) score=double(min(x,y))*100+max(x,y)-i*95;
  ranked.push_back({v,score-0.0001*i});
  if(x<0&&y<0)break;
 }
 sort(ranked.begin(),ranked.end(),[](auto a,auto b){return a.score>b.score;});return ranked;
}
bool search(int depth,string &out){
 int c=propagate();
 if(c!=-1){out=leaf(c);return true;}
 if(depth>=maxDepth||++nodes>budget)return false;
 int k=trail.size();
 auto ranked=ordered(depth,k);
 // A complete depth-first tree needs exactly one split at each node.
 // Different pivot candidates are useful only if a tight depth bound rules out the first.
 int take=depth+2>=maxDepth?min(3,(int)ranked.size()):1;
 for(int j=0;j<take;j++){
  int v=ranked[j].v;
  string p,n;
  assign(2*v,T+depth);bool ok=search(depth+1,p);backtrack(k);if(!ok)continue;
  assign(2*v+1,T+depth);ok=search(depth+1,n);backtrack(k);
  if(ok){out="["+to_string(v)+","+p+","+n+"]";return true;}
  if(nodes>budget)break;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<8){cerr<<"input output skip-file depth probes nodes variant [start end]\n";return 2;}
 ifstream in(argv[1]);ofstream dst(argv[2],ios::app);ifstream exclusions(argv[3]);set<int> skip;int pre;
 while(exclusions>>pre)skip.insert(pre);
 maxDepth=atoi(argv[4]);probeWidth=atoi(argv[5]);budget=atoi(argv[6]);variant=atoi(argv[7]);const int start=argc>8?atoi(argv[8]):0,end=argc>9?atoi(argv[9]):990;
 for(int i=0;i<B;i++){auto &r=rows[i];in>>r.size;if(r.size<1||r.size>3)abort();for(int j=0;j<r.size;j++){in>>r.a[j];occur[r.a[j]].push_back(i);freq[r.a[j]/2]++;}if(r.size==1)baseUnits.push_back(i);}
 vector<Word> cases(990);for(auto &x:cases){in>>x.i>>x.w;for(auto &l:x.units)in>>l;int m;in>>m;x.hints.resize(m);for(int &v:x.hints)in>>v;}if(!in)abort();
 sort(cases.begin(),cases.end(),[](const Word&a,const Word&b){return a.hints.size()!=b.hints.size()?a.hints.size()<b.hints.size():a.i<b.i;});
 int successes=0,tries=0;
 for(auto &s:cases){if(s.i<start||s.i>=end||skip.count(s.i))continue;tries++;active=s;backtrack(0);nodes=0;probeCount=0;
  for(int id:baseUnits){int l=rows[id].a[0];if(!vals[l/2])assign(l,id);}
  for(int j=0;j<U;j++){int l=s.units[j];if(!vals[l/2])assign(l,B+j);else if(vals[l/2]!=l)abort();}
  string result;if(search(0,result)){dst<<"{\"case\":"<<s.i<<",\"word\":"<<s.w<<",\"tree\":"<<result<<"}\n";dst.flush();successes++;}
  if(tries%50==0)cerr<<"tried "<<tries<<" found "<<successes<<"\n";
 }
 cerr<<"complete "<<tries<<" found "<<successes<<"\n";
}
