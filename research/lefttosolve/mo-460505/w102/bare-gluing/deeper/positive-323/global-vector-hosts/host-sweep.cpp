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
static Bits incidence[13][27];
static unsigned char forbidden[(n*n+7)/8],possible[(n*n+7)/8];
struct Pair {int d,s;};
struct Incident {uint16_t fragment,x,y,sum;};
static int add(int x,int y){return plus3[x][y];}
static int sub(int x,int y){return add(x,neg3[y]);}
static int line_id(int x,int y){array<int,4> p{rep3[x],rep3[y],rep3[add(x,y)],rep3[sub(x,y)]};sort(p.begin(),p.end());return p[0]*n+p[1];}
static bool test(const unsigned char*bits,int d,int s){int k=n*d+s;return (bits[k>>3]>>(k%8))&1;}
static void set_cell(unsigned char*bits,int d,int s){int k=n*d+s;bits[k>>3]|=1<<(k%8);}
static int combine(int old,int s){return old==-1||old==s?s:-2;}
// Additional constraints for a signed vector host on thirteen projective axes.
// A signed source carried by its table can force another local signed line. A
// nonzero forced family meeting a candidate host must lie wholly in that host:
// all four support directions are nonshort and such a direction has a unique host.
struct ExtraRules {
 struct Imp {int from,to;}; vector<Imp> implies[n];
 vector<vector<int>> forbiddenTogether[n];
 array<array<unsigned char,13>,m> rows{};
 long long changed=0, removed=0, scalarRows=0;
 void load(const string& path){
   ifstream in(path); if(!in)throw runtime_error("no signed rule input");
   char kind; size_t ni=0,nc=0;
   while(in>>kind){
     if(kind=='I'){int x,y;if(!(in>>x>>y)||x<0||x>=n*n||y<0||y>=n*n)throw runtime_error("bad signed consequence");
       implies[x/n].push_back({x,y});++ni;}
     else if(kind=='C'){int k;if(!(in>>k)||k<2||k>7)throw runtime_error("bad forbidden combination length");
       vector<int> cells(k);for(auto&v:cells)if(!(in>>v)||v<0||v>=n*n)throw runtime_error("bad forbidden literal");
       forbiddenTogether[cells[0]/n].push_back(move(cells));++nc;}
     else throw runtime_error("unknown signed rule tag");
   }
   if(!in.eof()||ni<390||nc!=8453)throw runtime_error("incomplete signed rule bank");
 }
 void filter(Bits& allow,const array<int,13>&axes,const int*marker,const int*local,const int*axisIndex,const int tag){
   struct Test {vector<int> lhs;int rhs;}; vector<Test> tests;
   auto inside=[&](int x){return marker[x]==tag;};
   auto encoded=[&](int v){return 27*axisIndex[v/n]+local[v%n];};
   auto fits=[&](int v){return inside(v/n)&&inside(v%n);};
   for(int d:axes){
     for(const auto& rule:implies[d]){
       if(!fits(rule.from))continue;
       int e=rule.to/n,t=rule.to%n;
       bool meets=inside(e)||(t!=0&&(inside(t)||inside(add(e,t))||inside(sub(e,t))));
       if(meets)tests.push_back({{encoded(rule.from)},fits(rule.to)?encoded(rule.to):-1});
     }
     for(const auto& clause:forbiddenTogether[d]){
       vector<int> hit;for(int v:clause){if(!fits(v))break;hit.push_back(encoded(v));}
       if(hit.size()==clause.size())tests.push_back({move(hit),-1});
     }
   }
   if(tests.empty())return;
   Bits initial=allow;
   for(const auto& test:tests){
     for(int j=0;j<words;j++){
       uint64_t prohibited=allow[j];
       for(int cell:test.lhs)prohibited&=incidence[cell/27][cell%27][j];
       if(test.rhs>=0)prohibited&=~incidence[test.rhs/27][test.rhs%27][j];
       allow[j]&=~prohibited;
     }
   }
   long long drop=0;for(int j=0;j<words;j++)drop+=__builtin_popcountll(initial[j]&~allow[j]);
   if(drop){changed++;}removed+=drop;
   if(tag%83==0){
     for(int i=0;i<m;i++)if(initial[i/64]&(uint64_t(1)<<(i%64))){
       bool good=true;auto carries=[&](int cell){return rows[i][cell/27]==cell%27;};
       for(const auto& test:tests){
         if(all_of(test.lhs.begin(),test.lhs.end(),carries)&&(test.rhs<0||!carries(test.rhs))){good=false;break;}
       }
       if(good!=bool(allow[i/64]&(uint64_t(1)<<(i%64))))throw runtime_error("scalar-template crosscheck disagrees");
       scalarRows++;
     }
   }
 }
};
int main(int argc,char**argv){
 if(argc<5||argc>7){cerr<<"usage: host-sweep directory begin end output-prefix [canonical-labels.bin]\n";return 2;}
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
 ExtraRules rules;if(argc==7)rules.load(argv[6]);
 ifstream tmpl(dir+"/templates.txt");for(int i=0;i<m;i++)for(int a=0;a<13;a++){if(!(tmpl>>s)||s<0||s>=27)throw runtime_error("bad intrinsic template");incidence[a][s][i/64]|=1ULL<<(i%64);rules.rows[i][a]=s;}
 if(tmpl>>s)throw runtime_error("too many templates");
 vector<uint32_t> labels;vector<uint32_t> seen;vector<uint16_t> firstCell;
 if(argc>=6){
  const size_t count=3481ULL*n;labels.resize(count);seen.assign(count,0);firstCell.resize(count);
  ifstream lb(argv[5],ios::binary);lb.read(reinterpret_cast<char*>(labels.data()),count*4);
  if(lb.gcount()!=static_cast<streamsize>(count*4)||lb.peek()!=EOF||*max_element(labels.begin(),labels.end())>=count)throw runtime_error("invalid membership labels");
 }
 vector<vector<Incident>> pairIncidence(n);
 unordered_map<int,vector<Pair>> two;
 ifstream ff(dir+"/fragments.txt");int id,len,fc=0;
 while(ff>>id>>len){if(id!=fc++||len<3||len>27)throw runtime_error("fragment framing");vector<int> F(len);for(int&x:F)ff>>x;
  if(!labels.empty())for(int i=1;i<len;i++)for(int j=0;j<i;j++){int x=F[i],y=F[j],d=rep3[sub(x,y)];
   pairIncidence[d].push_back({uint16_t(id),uint16_t(x),uint16_t(y),uint16_t(add(x,y))});}
  for(int i=2;i<len;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
   int x=F[i],y=F[j],z=F[k],u=rep3[sub(x,y)],v=rep3[sub(x,z)],w=rep3[sub(y,z)],ss=add(x,add(y,z));
   if(u==v){if(ss)throw runtime_error("invalid affine triple");one[u]=combine(one[u],ss);continue;}
   auto& rows=two[line_id(u,v)];for(int dd:{u,v,w}){auto it=find_if(rows.begin(),rows.end(),[&](Pair e){return e.d==dd;});if(it==rows.end())rows.push_back({dd,ss});else it->s=combine(it->s,ss);}
  }
 }
 if(fc!=3481||localLines.size()!=13)throw runtime_error("incidence inputs");
 int powers[7]={1,3,9,27,81,243,729};int marker[n]{},local[n]{},axisIndex[n]{},idx=0;long long visited=0,disjoint=0,prescribed=0,legal=0,tables=0;
 array<int,27> pts{};array<int,13> axes{},need{};Bits allow{};
 for(int p=0;p<5;p++)for(int q=p+1;q<6;q++)for(int r=q+1;r<7;r++){
  array<int,3> piv{p,q,r};vector<array<int,2>> freeEntry;
  for(int a=0;a<3;a++)for(int c=piv[a]+1;c<7;c++)if(c!=q&&c!=r&&c!=p)freeEntry.push_back({a,c});
  int choices=1;for(size_t k=0;k<freeEntry.size();k++)choices*=3;
  if(idx+choices<=begin||idx>=end){idx+=choices;continue;}
  for(int code=0;code<choices;code++,idx++){if(idx<begin||idx>=end)continue;visited++;
   int tag=idx+1;array<int,3> base{powers[p],powers[q],powers[r]};int digits=code;
   for(auto e:freeEntry){base[e[0]]+=(digits%3)*powers[e[1]];digits/=3;}
   pts[0]=0;for(int j=1;j<27;j++){int step=j%3?1:(j%9?3:9);pts[j]=add(pts[j-step],base[step==1?0:(step==3?1:2)]);}
   bool intersects=false;for(int a=0;a<13;a++){int dd=rep3[pts[localAxes[a]]];axes[a]=dd;if(native[dd]){intersects=true;break;}}
   if(intersects)continue;
   disjoint++;
   for(int j=0;j<27;j++){marker[pts[j]]=tag;local[pts[j]]=j;}
   need.fill(-1);bool conflict=false;for(int a=0;a<13;a++){int dd=axes[a];axisIndex[dd]=a;if(given[dd]>=0)need[a]=given[dd];if(one[dd]!=-1)need[a]=combine(need[a],one[dd]);}
   for(auto e:localLines){auto it=two.find(line_id(pts[e[0]],pts[e[1]]));if(it==two.end())continue;for(auto ob:it->second){int a=axisIndex[ob.d];need[a]=combine(need[a],ob.s);}}
   for(int a=0;a<13;a++)if(need[a]==-2||(need[a]>=0&&marker[need[a]]!=tag)){conflict=true;break;}
   if(conflict)continue;
   prescribed++;
   allow.fill(~0ULL);if(m%64)allow.back()=(1ULL<<(m%64))-1;
   for(int a=0;a<13;a++){
    int dd=axes[a],req=need[a];if(req>=0){if(test(forbidden,dd,req)||(req==0&&nonshort[dd])){allow.fill(0);break;}
      const auto& b=incidence[a][local[req]];for(int j=0;j<words;j++)allow[j]&=b[j];continue;}
    for(int v=0;v<27;v++)if(test(forbidden,dd,pts[v])||(!v&&nonshort[dd])){
      const auto& b=incidence[a][v];for(int j=0;j<words;j++)allow[j]&=~b[j];
    }
   }
   long long nvalid=0;for(auto v:allow)nvalid+=__builtin_popcountll(v);if(!nvalid)continue;
   if(!labels.empty()){
    array<uint16_t,351> parent{};for(int c=0;c<351;c++)parent[c]=c;
    auto root=[&](int c){while(parent[c]!=c){parent[c]=parent[parent[c]];c=parent[c];}return c;};
    for(int a=0;a<13;a++)for(Incident e:pairIncidence[axes[a]])for(int t=0;t<27;t++){
     int z=sub(pts[t],e.sum);if(z==e.x||z==e.y)continue;uint32_t group=labels[e.fragment*n+z];int cell=27*a+t;
     if(seen[group]!=uint32_t(tag)){seen[group]=tag;firstCell[group]=cell;continue;}
     int u=root(cell),v=root(firstCell[group]);if(u!=v)parent[max(u,v)]=min(u,v);
    }
    for(int cell=0;cell<351;cell++){int other=root(cell);if(cell==other)continue;const auto& a=incidence[cell/27][cell%27];const auto& b=incidence[other/27][other%27];
     for(int j=0;j<words;j++)allow[j]&=~(a[j]^b[j]);}
    nvalid=0;for(auto v:allow)nvalid+=__builtin_popcountll(v);if(!nvalid)continue;
   }
   if(argc==7){rules.filter(allow,axes,marker,local,axisIndex,tag);nvalid=0;for(auto v:allow)nvalid+=__builtin_popcountll(v);if(!nvalid)continue;}
   legal++;tables+=nvalid;
   for(int a=0;a<13;a++)for(int v=0;v<27;v++){int dd=axes[a],ss=pts[v];if(test(possible,dd,ss))continue;
    const auto& b=incidence[a][v];for(int j=0;j<words;j++)if(allow[j]&b[j]){set_cell(possible,dd,ss);break;}}
  }
 }
 if(idx!=925771||visited!=end-begin)throw runtime_error("incomplete reduced-echelon traversal");
 ofstream raw(out+".bin",ios::binary);raw.write(reinterpret_cast<char*>(possible),sizeof(possible));raw.close();
 long long cells=0;for(auto b:possible)cells+=__builtin_popcount(b);
 ofstream stats(out+".json");stats<<"{\"begin\":"<<begin<<",\"end\":"<<end<<",\"visited\":"<<visited<<",\"disjoint\":"<<disjoint<<",\"consistent_prescriptions\":"<<prescribed<<",\"supports\":"<<legal<<",\"templates\":"<<tables<<",\"possible_cells\":"<<cells<<",\"hosts_tightened_by_rules\":"<<rules.changed<<",\"templates_removed_by_rules\":"<<rules.removed<<",\"scalar_rows_checked\":"<<rules.scalarRows<<"}\n";
 cout<<"range "<<begin<<' '<<end<<" disjoint "<<disjoint<<" host geometries "<<legal<<" signed models "<<tables<<" distinct signed cells "<<cells<<"\n";
}
