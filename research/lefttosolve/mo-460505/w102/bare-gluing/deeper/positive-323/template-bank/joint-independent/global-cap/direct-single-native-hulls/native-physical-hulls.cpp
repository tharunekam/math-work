// Search all pairs of intersecting known lines, up to translations of F_3^7.
// A positive witness is replayed directly on its three seed points.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187;
static uint16_t plusT[N][N],minusT[N][N],op[N],projective[N];
static int original[N],lineSum[N];
static unsigned visited[N],serial=0;
struct Native {int s,id; array<int,13> d,t;};
struct Shape {vector<int> pts; array<int,3> seed;};
struct Evidence {int size=0; bool closed=false;};
int canon(int d,int t){return min({projective[d],projective[plusT[d][t]],projective[minusT[d][t]]})*N+t;}
void assign(int d,int t){for(int a:{(int)projective[d],(int)projective[plusT[d][t]],(int)projective[minusT[d][t]]}){if(lineSum[a]>=0&&lineSum[a]!=t)throw runtime_error("signed conflict");lineSum[a]=lineSum[op[a]]=t;}}
void init(){
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)plusT[x][y]=(x+y)%3+3*plusT[x/3][y/3];
 for(int x=0;x<N;x++){op[x]=plusT[x][x];projective[x]=min((int)op[x],x);}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)minusT[x][y]=plusT[x][op[y]];
 fill(original,original+N,-1);
}
Evidence grow(const int*seed,int len,vector<int>*output=nullptr){
 int pts[28]; int n=len; const unsigned seen=++serial;
 if(!seen)throw runtime_error("generation stamp overflow");
 for(int i=0;i<n;i++){pts[i]=seed[i];visited[pts[i]]=seen;}bool all=true;
 for(int i=1;i<n&&n<28;i++)for(int j=0;j<i&&n<28;j++){
  int x=pts[i],y=pts[j],t=lineSum[minusT[x][y]];if(t<0){all=false;continue;}
  int z=minusT[t][plusT[x][y]];if(visited[z]!=seen){visited[z]=seen;pts[n++]=z;}
 }
 if(output)output->assign(pts,pts+n);
 return {n,all&&n>3&&n<27};
}
bool rejected(Evidence a){return a.size>=28||a.closed;}
vector<Shape> baseShapes(const vector<int>&raw){
 map<vector<int>,array<int,3>> normalized;
 for(int a:raw)for(int b:raw){if(a>=b)continue;const int seed[]={0,a,b};vector<int>S;const auto res=grow(seed,3,&S);
  if(res.size<4)continue;
  if(rejected(res))throw runtime_error("base is already contradictory");
  vector<int> best;int shift=0;
  for(int x:S){vector<int> X;for(int y:S)X.push_back(minusT[y][x]);sort(X.begin(),X.end());if(best.empty()||X<best){best=move(X);shift=x;}}
  normalized.emplace(best,array<int,3>{minusT[0][shift],minusT[a][shift],minusT[b][shift]});
 }
 vector<Shape> out;for(auto&p:normalized)out.push_back({p.first,p.second});return out;
}
struct Search {
 vector<int> baseRaw;vector<Shape> shapes;array<vector<int>,N> postings;
 Search(){
  for(int i=1;i<N;i++)if(original[i]>=0)baseRaw.push_back(i);
  shapes=baseShapes(baseRaw);if(shapes.size()!=3529)throw runtime_error("incorrect original signed catalogue");
  for(int i=0;i<(int)shapes.size();i++){set<int> missing;for(int x:shapes[i].pts)for(int y:shapes[i].pts)if(x>y){int d=projective[minusT[x][y]];if(original[d]<0)missing.insert(d);}for(int d:missing)postings[d].push_back(i);}
 }
 void configure(const vector<int>&extra){copy(original,original+N,lineSum);for(int k:extra)assign(k/N,k%N);}
 bool witness(const Native& h,ofstream& out){
  vector<int> extra,raw;for(int i=0;i<13;i++)if(original[h.d[i]]<0){raw.push_back(h.d[i]);raw.push_back(op[h.d[i]]);extra.push_back(canon(h.d[i],h.t[i]));}
  sort(extra.begin(),extra.end());extra.erase(unique(extra.begin(),extra.end()),extra.end());configure(extra);
  auto save=[&](array<int,3> seed){
   auto exact=grow(seed.data(),3);if(!rejected(exact))throw runtime_error("incorrect normalized witness");
   vector<int> minimal=extra;
   for(int k:extra){vector<int> trial;for(int v:minimal)if(v!=k)trial.push_back(v);configure(trial);if(rejected(grow(seed.data(),3)))minimal=trial;}
   configure(minimal);exact=grow(seed.data(),3);if(!rejected(exact))throw runtime_error("minimization failure");
   out<<h.s<<' '<<h.id<<' '<<seed[0]<<' '<<seed[1]<<' '<<seed[2]<<' '<<exact.size<<' '<<(exact.closed?1:0)<<' '<<minimal.size();for(int k:minimal)out<<' '<<k;out<<'\n';return true;
  };
  vector<bool> used(shapes.size());for(int d:raw)if(d==projective[d])for(int i:postings[d])if(!used[i]){
   used[i]=true;const auto &q=shapes[i];if(rejected(grow(q.pts.data(),(int)q.pts.size())))return save(q.seed);
  }
  vector<int> all=baseRaw;all.insert(all.end(),raw.begin(),raw.end());
  for(int a:raw)for(int b:all){if(a==b||(original[b]<0&&a>b))continue;if(minusT[lineSum[a]][a]==b)continue;array<int,3> seed={0,a,b};
   if(rejected(grow(seed.data(),3)))return save(seed);
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=5)throw runtime_error("INPUT BEGIN END OUTPUT");
 ifstream in(argv[1]);int lo=stoi(argv[2]),hi=stoi(argv[3]);ofstream out(argv[4]);
 if(!in||!out)throw runtime_error("file unavailable");
 init();int n;in>>n;if(n!=109)throw runtime_error("incorrect base size");
 for(int i=0;i<n;i++){int d,t;in>>d>>t;original[d]=original[op[d]]=t;}copy(original,original+N,lineSum);Search search;
 in>>n;if(lo<0||lo>=hi||hi>n)throw runtime_error("invalid interval");
 int found=0;for(int index=0;index<hi;index++){Native h{};in>>h.s>>h.id;for(int j=0;j<13;j++)in>>h.d[j]>>h.t[j];if(!in)throw runtime_error("malformed row");
  if(index>=lo&&search.witness(h,out))found++;
 }
 out.flush();if(!out)throw runtime_error("receipt write failed");
 cout<<"rows "<<lo<<".."<<hi<<", independent bare shapes "<<search.shapes.size()<<", positive witnesses "<<found<<'\n';
}
