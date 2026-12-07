// Stream all two-line membership implications between the selected native marks.
// A binary record holds canonical signed families, their common unknown class,
// and two physical line witnesses (respectively forcing inside and outside).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
using Edge=array<uint16_t,6>;
static int field[81][81],negv[N];
int add(int a,int b){return field[a%81][b%81]+81*field[a/81][b/81];}
int rep(int a){return min(a,negv[a]);}
vector<int> arms(int a,int s){vector<int> v={a,rep(add(a,s)),rep(add(negv[a],s))};sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());return v;}
uint32_t family(int a,int s){return arms(a,s)[0]*N+s;}
template<class T> vector<T> readall(const string&name,size_t count){
 vector<T> v(count);ifstream f(name,ios::binary);if(!f.read(reinterpret_cast<char*>(v.data()),count*sizeof(T))||f.peek()!=EOF)throw runtime_error("incorrect size: "+name);return v;
}
uint16_t u16(const uint8_t*p){return p[0]+256*p[1];}
struct Atom {int id,axis,sum;};
struct Inside {int next;uint16_t index;Edge line;};
int main(int argc,char**argv){
 if(argc!=4)throw runtime_error("usage: all-native-junctions first_negative_fragment past_last prefix");
 int first=stoi(argv[1]),last=stoi(argv[2]);string prefix=argv[3];if(first<0||last>F||last<=first)throw runtime_error("range");
 for(int a=0;a<81;++a)for(int b=0;b<81;++b)for(int k=1;k<81;k*=3)field[a][b]+=((a/k+b/k)%3)*k;
 for(int a=0;a<N;++a)negv[a]=add(a,a);
 vector<uint8_t> bank=readall<uint8_t>("native.bin",3299120);set<uint32_t> original;int a,t;
 ifstream signs("native-initial.txt");while(signs>>a>>t)original.insert(family(a,t));
 map<uint32_t,int> modes;
 for(size_t i=0;i<bank.size();i+=55){int mark=bank[i];if(mark!=19&&mark!=33)continue;
  for(int j=0;j<13;++j){int d=u16(&bank[i+3+j*4]),s=u16(&bank[i+5+j*4]);uint32_t fam=family(d,s);if(!original.count(fam))modes[fam]|=mark==19?1:2;}
 }
 vector<uint32_t> keys;vector<int> mark;vector<Atom> atoms;
 for(auto kv:modes){int i=keys.size(),d=kv.first/N,s=kv.first%N;keys.push_back(kv.first);mark.push_back(kv.second);for(int e:arms(d,s))atoms.push_back({i,e,s});}
 if(keys.size()!=1878)throw runtime_error("signed family domain");
 auto ids=readall<uint32_t>("export.groups",F*N);auto flags=readall<uint8_t>("physical-6118.bin",F*N);vector<uint8_t> base(F*N,0);
 vector<vector<int>> anchors(F);for(int i=0;i<F*N;++i){base[ids[i]]|=flags[i];if(flags[i]==1)anchors[i/N].push_back(i%N);}
 auto scan=[&](int lo,int hi,int polarity,auto visit){
  for(int f=lo;f<hi;++f)for(int x:anchors[f])for(auto k:atoms)for(int d:{k.axis,negv[k.axis]}){
   int y=add(x,d),z=add(k.sum,negv[add(x,y)]);if(y>=z)continue;
   int p=ids[f*N+y],q=ids[f*N+z],v=base[p],w=base[q];
   if(v&&w&&v!=w)throw runtime_error("direct original forbidden label present in native bank");
   int target=(v==polarity&&!w)?q:(w==polarity&&!v)?p:-1;
   if(target>=0)visit(target,k.id,Edge{(uint16_t)f,(uint16_t)x,(uint16_t)y,(uint16_t)z,(uint16_t)k.axis,(uint16_t)k.sum});
  }
 };
 vector<int> head(F*N,-1);vector<Inside> positive;
 scan(0,F,1,[&](int c,int i,Edge e){
  for(int j=head[c];j!=-1;j=positive[j].next)if(positive[j].index==i)return;
  positive.push_back({head[c],(uint16_t)i,e});head[c]=(int)positive.size()-1;
 });
 cout<<"positive incidence/sign pairs "<<positive.size()<<" over 3481 fragments"<<endl;
 vector<uint8_t> seen(keys.size()*keys.size(),0);int total=0,singles=0;
 for(int start=first;start<last;start+=64){
  int stop=min(start+64,last);string name=prefix+"-"+to_string(start)+"-"+to_string(stop)+".bin";ofstream out(name+".partial",ios::binary);int rows=0;
  scan(start,stop,2,[&](int c,int i,Edge en){
   for(int j=head[c];j!=-1;j=positive[j].next){int h=positive[j].index;
    if(i!=h&&(!(mark[i]&1)||!(mark[h]&2))&&(!(mark[i]&2)||!(mark[h]&1)))continue;
    int a=min(h,i),b=max(h,i);auto& flag=seen[a*keys.size()+b];if(flag)continue;flag=1;
    uint32_t hdr[3]={keys[a],keys[b],(uint32_t)c};
    out.write((char*)hdr,sizeof hdr);out.write((char*)positive[j].line.data(),12);out.write((char*)en.data(),12);
    ++rows;++total;if(a==b)++singles;
   }
  });
  out.close();if(!out||rename((name+".partial").c_str(),name.c_str()))throw runtime_error("checkpoint write");
  cout<<start<<" "<<stop<<" new modes "<<rows<<" cumulative "<<total<<" singles "<<singles<<endl;
 }
}
