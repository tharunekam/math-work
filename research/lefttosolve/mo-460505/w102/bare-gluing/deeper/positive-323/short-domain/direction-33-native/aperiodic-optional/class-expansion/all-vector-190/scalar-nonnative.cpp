#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int n=2187,m=3744,words=(m+63)/64;
using Bits=array<uint64_t,words>;
static int16_t plus3[n][n],neg3[n],rep3[n];
static unsigned char forbidden[(n*n+7)/8],possible[(n*n+7)/8];
struct Pair {int d,s;};
static int add(int x,int y){return plus3[x][y];}
static int sub(int x,int y){return add(x,neg3[y]);}
static int line_id(int x,int y){array<int,4> p{rep3[x],rep3[y],rep3[add(x,y)],rep3[sub(x,y)]};sort(p.begin(),p.end());return p[0]*n+p[1];}
static bool test(const unsigned char*bits,int d,int s){int k=n*d+s;return (bits[k>>3]>>(k%8))&1;}
static void set_cell(unsigned char*bits,int d,int s){int k=n*d+s;bits[k>>3]|=1<<(k%8);}
static int combine(int old,int s){return old==-1||old==s?s:-2;}

// Scalar incidence-class and signed-clause verifier. The quotient traversal,
// bare fragment prescriptions, and physical arithmetic above come from
// global-vector-hosts/quotient-check.cpp. All selected table cells are tested
// directly against equivalence groups and conditionals in this extension.
struct PhysicalPair { int plane, x, y, sum; };
struct Clause { vector<int> antecedent; int consequent; };
struct ScalarChecks {
 vector<uint32_t> groups, stamps;
 vector<uint16_t> first;
 vector<PhysicalPair> pairs[n];
 vector<Clause> clauses[n];
 vector<pair<int,int>> equations;
 vector<Clause> active;
 void load(const string& labels,const string& facts) {
  const size_t length=3481U*n;
  groups.resize(length);stamps.resize(length,0);first.resize(length);
  ifstream gin(labels,ios::binary);gin.read(reinterpret_cast<char*>(groups.data()),length*sizeof(uint32_t));
  if(gin.gcount()!=static_cast<streamsize>(length*sizeof(uint32_t))||gin.peek()!=EOF||
     *max_element(groups.begin(),groups.end())>=length)throw runtime_error("Invalid canonical physical partition");
  ifstream in(facts);char kind;int implications=0,forbiddenSets=0;
  while(in>>kind) {
   Clause rule;
   if(kind=='I'){int source,target;if(!(in>>source>>target))throw runtime_error("Incomplete implication");rule={{source},target};implications++;}
   else if(kind=='C'){int size;if(!(in>>size)||size<2||size>7)throw runtime_error("Invalid clause");rule.consequent=-1;rule.antecedent.resize(size);
    for(int& cell:rule.antecedent)if(!(in>>cell))throw runtime_error("Incomplete conjunction");
    forbiddenSets++;}
   else throw runtime_error("Invalid signed rule type");
   for(int cell:rule.antecedent)if(cell<0||cell>=n*n)throw runtime_error("Unrecognized signed antecedent");
   if(rule.consequent < -1 || rule.consequent>=n*n)throw runtime_error("Unrecognized signed consequence");
   clauses[rule.antecedent.front()/n].push_back(move(rule));
  }
  if(forbiddenSets!=8453||implications<390||!in.eof())throw runtime_error("Signed ledger size");
 }
 void prepare(const array<int,27>& points,const array<int,13>& axes,
              const int* marker,const int* local,const int* index,int tag) {
  equations.clear();active.clear();
  array<int,351> group{};for(int j=0;j<351;j++)group[j]=j;
  auto find=[&](int cell){while(group[cell]!=cell){group[cell]=group[group[cell]];cell=group[cell];}return cell;};
  for(int a=0;a<13;a++)for(const auto& p:pairs[axes[a]])for(int t=0;t<27;t++) {
   int z=sub(points[t],p.sum);if(z==p.x||z==p.y)continue;
   const int cell=a*27+t;uint32_t physical=groups[p.plane*n+z];
   if(stamps[physical]!=uint32_t(tag)){stamps[physical]=tag;first[physical]=cell;}
   else {const int x=find(cell),y=find(first[physical]);if(x!=y)group[x]=y;}
  }
  for(int cell=0;cell<351;cell++){const int g=find(cell);if(g!=cell)equations.emplace_back(g,cell);}
  auto inside=[&](int x){return marker[x]==tag;};
  auto inSpace=[&](int cell){return inside(cell/n)&&inside(cell%n);};
  auto encode=[&](int cell){return 27*index[cell/n]+local[cell%n];};
  for(int a:axes)for(const Clause& rule:clauses[a]) {
   Clause test;bool fits=true;
   for(int cell:rule.antecedent){if(!inSpace(cell)){fits=false;break;}test.antecedent.push_back(encode(cell));}
   if(!fits)continue;
   test.consequent=-1;
   if(rule.consequent>=0){const int d=rule.consequent/n,t=rule.consequent%n;
    if(!(inside(d)||(t!=0&&(inside(t)||inside(add(d,t))||inside(sub(d,t))))))continue;
    if(inSpace(rule.consequent))test.consequent=encode(rule.consequent);
   }
   active.push_back(move(test));
  }
 }
 bool satisfies(const array<uint8_t,13>& table) const {
  const auto carries=[&](int cell){return table[cell/27]==cell%27;};
  for(auto [i,j]:equations)if(carries(i)!=carries(j))return false;
  for(const auto& rule:active) {
   bool antecedent=true;for(int cell:rule.antecedent)if(!carries(cell)){antecedent=false;break;}
   if(antecedent&&(rule.consequent<0||!carries(rule.consequent)))return false;
  }
  return true;
 }
};

int main(int argc,char**argv){
 if(argc!=7){cerr<<"usage: scalar directory begin end output-prefix canonical.groups signed-rules.txt\n";return 2;}
 ScalarChecks checks;checks.load(argv[5],argv[6]);
 string dir=argv[1],out=argv[4];int begin=stoi(argv[2]),end=stoi(argv[3]);if(begin<0||end>925771||begin>=end)return 2;
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)plus3[x][y]=(x+y)%3+3*plus3[x/3][y/3];
 vector<int> localAxes;for(int x=0;x<n;x++){neg3[x]=add(x,x);rep3[x]=min(x,int(neg3[x]));if(x>0&&x<27&&x==rep3[x])localAxes.push_back(x);}
 vector<array<int,2>> localLines;for(int a:localAxes)for(int b:localAxes)if(a<b&&line_id(a,b)==n*a+b)localLines.push_back({a,b});
 array<int,n> given,one;given.fill(-1);one.fill(-1);array<bool,n> native{},nonshort{};
 int d,s;ifstream pres(dir+"/initial.txt");while(pres>>d>>s){given[d]=s;if(s){nonshort[d]=true;nonshort[rep3[s]]=true;}}
 if(count_if(given.begin(),given.end(),[](int x){return x>=0;})!=109)throw runtime_error("bare signed fact count");
 ifstream non(dir+"/nonshort.txt");while(non>>d)nonshort[d]=true;
 ifstream ng(dir+"/native.txt");int ns=0;while(ng>>d){native[d]=true;++ns;}if(ns!=144)throw runtime_error("native support count");
 ifstream mask(dir+"/forbidden.bin",ios::binary);mask.read(reinterpret_cast<char*>(forbidden),sizeof(forbidden));if(mask.gcount()!=sizeof(forbidden)||mask.peek()!=EOF)throw runtime_error("bad signed mask");
 array<array<uint8_t,13>,m> rows{};
 ifstream tmpl(dir+"/templates.txt");for(int i=0;i<m;i++)for(int a=0;a<13;a++){if(!(tmpl>>s)||s<0||s>=27)throw runtime_error("bad intrinsic template");rows[i][a]=s;}
 if(tmpl>>s)throw runtime_error("too many templates");
 unordered_map<int,vector<Pair>> two;
 ifstream ff(dir+"/fragments.txt");int id,len,fc=0;
 while(ff>>id>>len){if(id!=fc++||len<3||len>27)throw runtime_error("fragment framing");vector<int> F(len);for(int&x:F)ff>>x;
  for(int i=1;i<len;i++)for(int j=0;j<i;j++)checks.pairs[rep3[sub(F[i],F[j])]].push_back({id,F[i],F[j],add(F[i],F[j])});
  for(int i=2;i<len;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
   int x=F[i],y=F[j],z=F[k],u=rep3[sub(x,y)],v=rep3[sub(x,z)],w=rep3[sub(y,z)],ss=add(x,add(y,z));
   if(u==v){if(ss)throw runtime_error("invalid affine triple");one[u]=combine(one[u],ss);continue;}
   auto& rows=two[line_id(u,v)];for(int dd:{u,v,w}){auto it=find_if(rows.begin(),rows.end(),[&](Pair e){return e.d==dd;});if(it==rows.end())rows.push_back({dd,ss});else it->s=combine(it->s,ss);}
  }
 }
 if(fc!=3481||localLines.size()!=13)throw runtime_error("incidence inputs");
 int marker[n]{},local[n]{},axisIndex[n]{},idx=0;long long visited=0,disjoint=0,prescribed=0,legal=0,tables=0;
 array<int,27> pts{};array<int,13> axes{},need{};
 auto visit=[&](array<int,3> base){const int now=idx++;if(now<begin||now>=end)return;int tag=now+1;visited++;
   pts[0]=0;for(int j=1;j<27;j++){int step=j%3?1:(j%9?3:9);pts[j]=add(pts[j-step],base[step==1?0:(step==3?1:2)]);}
   bool intersects=false;for(int a=0;a<13;a++){int dd=rep3[pts[localAxes[a]]];axes[a]=dd;if(native[dd]){intersects=true;break;}}
   if(intersects)return;
   disjoint++;
   for(int j=0;j<27;j++){marker[pts[j]]=tag;local[pts[j]]=j;}
   need.fill(-1);bool conflict=false;for(int a=0;a<13;a++){int dd=axes[a];axisIndex[dd]=a;if(given[dd]>=0)need[a]=given[dd];if(one[dd]!=-1)need[a]=combine(need[a],one[dd]);}
   for(auto e:localLines){auto it=two.find(line_id(pts[e[0]],pts[e[1]]));if(it==two.end())continue;for(auto ob:it->second){int a=axisIndex[ob.d];need[a]=combine(need[a],ob.s);}}
   for(int a=0;a<13;a++)if(need[a]==-2||(need[a]>=0&&marker[need[a]]!=tag)){conflict=true;break;}
   if(conflict)return;
   prescribed++;
   uint32_t accepted[13]{};long long nvalid=0;
   uint8_t permitted[13][27]{};
   for(int a=0;a<13;a++)for(int t=0;t<27;t++){int dd=axes[a],v=pts[t];permitted[a][t]=(need[a]<0||need[a]==v)&&!test(forbidden,dd,v)&&(v||!nonshort[dd]);}
   bool checksReady=false;
   for(const auto& T:rows){bool good=true;for(int a=0;a<13;a++)if(!permitted[a][T[a]]){good=false;break;}
    if(good){if(!checksReady){checks.prepare(pts,axes,marker,local,axisIndex,tag);checksReady=true;}if(!checks.satisfies(T))continue;nvalid++;for(int a=0;a<13;a++)accepted[a]|=uint32_t(1)<<T[a];}}
   if(!nvalid)return;
   legal++;tables+=nvalid;
   for(int a=0;a<13;a++)for(int t=0;t<27;t++)if((accepted[a]>>t)&1)set_cell(possible,axes[a],pts[t]);
 };
 // Intersect with the last-coordinate hyperplane to get a unique 2-plane U.
 // The new vector e+h is canonical when h is its least representative modulo U.
 for(int power=9;power<=729;power*=3){
  vector<int> dirs;for(int u=1;u<power;u++)if(u==rep3[u])dirs.push_back(u);
  for(int u:dirs)for(int v:dirs){if(u>=v||line_id(u,v)!=n*u+v)continue;
   const array<int,9> U={0,u,neg3[u],v,neg3[v],add(u,v),sub(u,v),sub(v,u),neg3[add(u,v)]};
   array<bool,729> done{};for(int h=0;h<power;h++)if(!done[h]){for(int z:U)done[add(h,z)]=true;visit({u,v,power+h});}
  }
 }
 if(idx!=925771||visited!=end-begin)throw runtime_error("incomplete reduced-echelon traversal");
 ofstream raw(out+".bin",ios::binary);raw.write(reinterpret_cast<char*>(possible),sizeof(possible));raw.close();
 long long cells=0;for(auto b:possible)cells+=__builtin_popcount(b);
 ofstream stats(out+".json");stats<<"{\"begin\":"<<begin<<",\"end\":"<<end<<",\"visited\":"<<visited<<",\"disjoint\":"<<disjoint<<",\"consistent_prescriptions\":"<<prescribed<<",\"supports\":"<<legal<<",\"templates\":"<<tables<<",\"possible_cells\":"<<cells<<"}\n";
 cout<<"range "<<begin<<' '<<end<<" disjoint "<<disjoint<<" host geometries "<<legal<<" signed models "<<tables<<" distinct signed cells "<<cells<<"\n";
}
