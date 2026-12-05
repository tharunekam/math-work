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
int main(int argc,char**argv){
 if(argc!=5){cerr<<"usage: host-sweep directory begin end output-prefix\n";return 2;}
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
   for(const auto& T:rows){bool good=true;for(int a=0;a<13;a++)if(!permitted[a][T[a]]){good=false;break;}
    if(good){nvalid++;for(int a=0;a<13;a++)accepted[a]|=uint32_t(1)<<T[a];}}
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
