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
#include <unordered_map>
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
   int target=(polarity==0&&!v&&!w&&p!=q)?p:(polarity!=0&&v==polarity&&!w)?q:(polarity!=0&&w==polarity&&!v)?p:-1;
   if(target>=0)visit(target,k.id,Edge{(uint16_t)f,(uint16_t)x,(uint16_t)y,(uint16_t)z,(uint16_t)k.axis,(uint16_t)k.sum});
  }
 };
 vector<int> head(F*N,-1);vector<Inside> positive;
 scan(0,F,1,[&](int c,int i,Edge e){
  for(int j=head[c];j!=-1;j=positive[j].next)if(positive[j].index==i)return;
  positive.push_back({head[c],(uint16_t)i,e});head[c]=(int)positive.size()-1;
 });
 cout<<"positive incidence/sign pairs "<<positive.size()<<" over 3481 fragments"<<endl;
 constexpr int WORDS=34;
 using Bits=array<uint64_t,WORDS>;
 vector<Bits> carriers(keys.size());vector<array<int,2>> roster;
 for(size_t i=0;i<bank.size();i+=55){int sup=bank[i];if(sup!=19&&sup!=33)continue;
  int row=roster.size();roster.push_back({sup,u16(&bank[i+1])});
  for(int j=0;j<13;++j){int d=u16(&bank[i+3+j*4]),v=u16(&bank[i+5+j*4]);auto f=family(d,v);if(original.count(f))continue;
   auto it=lower_bound(keys.begin(),keys.end(),f);if(it==keys.end()||*it!=f)throw runtime_error("native carrier key");
   carriers[it-keys.begin()][row/64]|=1ull<<(row%64);
  }
 }
 if(roster.size()!=2163)throw runtime_error("carrier roster");
 vector<uint8_t> pair_possible(keys.size()*keys.size());
 for(size_t i=0;i<keys.size();++i)for(size_t j=i;j<keys.size();++j)for(int k=0;k<WORDS;++k)if(carriers[i][k]&carriers[j][k]){
  pair_possible[i*keys.size()+j]=pair_possible[j*keys.size()+i]=1;break;
 }
 struct Mid{int next,truth;uint16_t label;Edge line;};
 unordered_map<int,int> middle_head;vector<Mid> mids;
 scan(0,F,0,[&](int unused,int j,Edge bridge){
  int p=ids[bridge[0]*N+bridge[2]],q=ids[bridge[0]*N+bridge[3]];
  for(auto endpoints:{array<int,2>{p,q},array<int,2>{q,p}}){
   int c=endpoints[0],e=endpoints[1];
   for(int a=head[c];a>=0;a=positive[a].next){int i=positive[a].index;if(!pair_possible[i*keys.size()+j])continue;
    auto it=middle_head.find(e);int old=it==middle_head.end()?-1:it->second;
    bool present=false;for(int h=old;h>=0;h=mids[h].next){
     int u=positive[mids[h].truth].index,v=mids[h].label;
     if(min(u,v)==min(i,j)&&max(u,v)==max(i,j)){present=true;break;}
    }
    if(!present){mids.push_back({old,a,(uint16_t)j,bridge});middle_head[e]=mids.size()-1;}
   }
  }
 });
 cout<<"two-step incidence and label-set consequences "<<mids.size()<<" on "<<middle_head.size()<<" classes"<<endl;
 Bits removed{};int total=0;
 for(int start=first;start<last;start+=64){int stop=min(start+64,last);string dst=prefix+"-"+to_string(start)+"-"+to_string(stop)+".txt";ofstream out(dst+".partial");int found=0;
  scan(start,stop,2,[&](int c,int k,Edge exterior){
   auto it=middle_head.find(c);if(it==middle_head.end())return;
   for(int j=it->second;j>=0;j=mids[j].next){
    auto &m=mids[j];auto &t=positive[m.truth];int a=t.index,b=m.label;
    if(!pair_possible[a*keys.size()+k]||!pair_possible[b*keys.size()+k])continue;
    vector<int> new_rows;
    for(int wi=0;wi<WORDS;++wi){uint64_t word=carriers[a][wi]&carriers[b][wi]&carriers[k][wi]&~removed[wi];
     removed[wi]|=word;while(word){int bit=__builtin_ctzll(word);new_rows.push_back(64*wi+bit);word&=word-1;}
    }
    if(new_rows.empty())continue;
    out<<keys[a]<<' '<<keys[b]<<' '<<keys[k];
    for(const auto& line:{t.line,m.line,exterior})for(auto value:line)out<<' '<<value;
    out<<' '<<new_rows.size();for(int ix:new_rows){out<<' '<<roster[ix][0]<<' '<<roster[ix][1];++total;++found;}out<<'\n';
   }
  });
  out.close();if(!out||rename((dst+".partial").c_str(),dst.c_str()))throw runtime_error("three-step receipt");
  if(found||stop==last)cout<<start<<" "<<stop<<" new rejected native rows "<<found<<" cumulative "<<total<<endl;
 }
}
