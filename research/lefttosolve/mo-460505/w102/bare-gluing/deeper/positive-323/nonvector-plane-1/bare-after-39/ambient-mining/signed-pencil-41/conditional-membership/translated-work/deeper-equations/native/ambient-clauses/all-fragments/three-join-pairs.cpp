// Screen the original 513,500 surviving support-19/33 pairs against every
// length-three, originally anchored physical membership implication.
// The first example for each further reduction is retained in the proof shards.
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
 if(argc!=4)throw runtime_error("usage: three-join-pairs first_negative_fragment past_last prefix");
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
   for(int a=head[c];a>=0;a=positive[a].next){int i=positive[a].index;if(!pair_possible[i*keys.size()+j] && !((mark[i]&1 && mark[j]&2)||(mark[j]&1 && mark[i]&2)))continue;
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

 constexpr size_t NR=26,NL=9;
 using Right=array<uint64_t,NR>;using Left=array<uint64_t,NL>;
 vector<Right> right(keys.size());vector<Left> left(keys.size());
 int lsize=0,rsize=0;
 for(size_t row=0;row<roster.size();++row){
  bool isl=roster[row][0]==19;int n=isl?lsize++:rsize++;
  for(size_t f=0;f<keys.size();++f)if(carriers[f][row/64] & (1ull<<(row%64))){
   if(isl)left[f][n/64]|=1ull<<(n%64);else right[f][n/64]|=1ull<<(n%64);
  }
 }
 if(lsize!=515||rsize!=1648)throw runtime_error("native population changed");
 auto bytes=readall<uint8_t>("residual-pairs.bin",515*206);
 vector<Right> residual(515);int initial=0;
 for(int i=0;i<515;i++)for(int b=0;b<206;b++){
  residual[i][b/8]|=uint64_t(bytes[206*i+b])<<(8*(b%8));initial+=__builtin_popcount(bytes[206*i+b]);
 }
 if(initial!=513500)throw runtime_error("wrong residual native-pair frontier");
 auto prune=[&](array<int,3> f){
  int count=0;
  // Each possible native support 19 row belongs to one exact three-bit type.
  for(int mask=0;mask<8;mask++){
   Left eligible{};Right partners{};
   bool anyLeft=false,anyRight=false;
   for(size_t word=0;word<NL;word++){
    uint64_t v=~0ull;for(int j=0;j<3;j++)v &= mask>>j&1 ? left[f[j]][word] : ~left[f[j]][word];
    if(word==NL-1)v&=7;eligible[word]=v;anyLeft|=v!=0;
   }
   if(!anyLeft)continue;
   for(size_t word=0;word<NR;word++){
    uint64_t v=~0ull;for(int j=0;j<3;j++)if(!(mask>>j&1))v &= right[f[j]][word];
    if(word==NR-1)v&=((1ull<<48)-1);partners[word]=v;anyRight|=v!=0;
   }
   if(!anyRight)continue;
   for(size_t word=0;word<NL;word++){
    uint64_t bits=eligible[word];while(bits){
     auto& avail=residual[64*word+__builtin_ctzll(bits)];bits&=bits-1;
     for(size_t k=0;k<NR;k++){
      uint64_t hit=avail[k]&partners[k];count+=__builtin_popcountll(hit);avail[k]^=hit;
     }
    }
   }
  }
  return count;
 };
 set<uint64_t> visited;int removed=0,num=0;
 for(int start=first;start<last;start+=64){
  int stop=min(start+64,last);string path=prefix+"-"+to_string(start)+"-"+to_string(stop)+".bin";
  ofstream out(path+".partial",ios::binary);
  scan(start,stop,2,[&](int c,int k,Edge exterior){
   auto it=middle_head.find(c);if(it==middle_head.end())return;
   for(int j=it->second;j>=0;j=mids[j].next){
    auto &m=mids[j];auto &t=positive[m.truth];int a=t.index,b=m.label;
    if(!pair_possible[a*keys.size()+b]&&!pair_possible[a*keys.size()+k]&&!pair_possible[b*keys.size()+k])continue;
    array<int,3> f={a,b,k};sort(f.begin(),f.end());uint64_t code=f[0]+uint64_t(2048)*f[1]+uint64_t(4194304)*f[2];
    if(!visited.insert(code).second)continue;
    int cnt=prune(f);if(!cnt)continue;removed+=cnt;num++;
    uint32_t hdr[4]={keys[a],keys[b],keys[k],(uint32_t)cnt};out.write(reinterpret_cast<char*>(hdr),sizeof(hdr));
    for(const auto &e:{t.line,m.line,exterior})out.write(reinterpret_cast<const char*>(e.data()),12);
   }
  });
  out.close();if(!out||rename((path+".partial").c_str(),path.c_str()))throw runtime_error("proof shard");
  cout<<start<<" "<<stop<<" sound paths "<<num<<" removed "<<removed<<" remaining "<<initial-removed<<endl;
 }
 ofstream end(prefix+"-residual.bin",ios::binary);
 for(const auto &row:residual)for(int b=0;b<206;b++)end.put(char(row[b/8]>>(8*(b%8))));
 if(!end)throw runtime_error("final residual");
}
