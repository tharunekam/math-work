// Independent original-coordinate matching audit; no signed-crossing inference and no symmetry quotient.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <bitset>
#include <fstream>
#include <map>
#include <vector>
using namespace std;
using Mask=vector<uint64_t>;
void setbit(Mask& a,int i){a[i/64]|=1ULL<<(i%64);}
void merge_into(Mask& a,const Mask& b){for(size_t i=0;i<a.size();++i)a[i]|=b[i];}
int tern[729][729],negative[729],canonical[729];
int plusp(int a,int b){int s=0,w=1;while(a||b){s+=w*((a%3+b%3)%3);w*=3;a/=3;b/=3;}return s;}
struct Option{int id,first,second;array<int,9> plane;};
struct Audit{
 array<int,20> v;vector<pair<int,int>> family;vector<Option> options;vector<Mask> group,point,allpoint,negativepoint,banpoint,banplane;array<vector<Mask>,20> slot;
 int words; uint64_t nodes=0,dead=0; bool found=false;vector<int>path,solution,coordinates;int solvedPattern=-1;
 using Fam=bitset<192>;
 vector<int>sat,matched;vector<Fam>patterns;
 struct State{Fam common,available;Mask drop;};
 map<vector<int>,State>states;
 const State& state(const vector<int>&ids){
  auto it=states.find(ids);if(it!=states.end())return it->second;
  State val;val.common.set();for(int i:ids){val.common&=patterns[i];val.available|=patterns[i];}
  val.drop=Mask(words);for(size_t i=0;i<family.size();i++)if(!val.available[i])merge_into(val.drop,group[i]);
  return states.emplace(ids,move(val)).first->second;
 }
 Audit(array<int,20> input,array<array<int,4>,6>b,vector<pair<int,int>> families,vector<int> full,vector<int>known,vector<Fam>pat) : v(input),family(families),sat(full),matched(known),patterns(pat){
  bool deny[729]={},mark[729]={};
  for(int x:v)mark[x]=deny[x]=true;
  auto block_pair=[&](int a,int c){for(int s:{v[c],negative[v[c]]})deny[canonical[tern[v[a]][s]]]=true;};
  for(auto& B:b)for(int a:B)for(int c:B)if(a<c)block_pair(a,c);
  Fam common;common.set();for(auto p:patterns)common&=p;
  for(size_t i=0;i<family.size();i++)if(common[i])block_pair(family[i].first,family[i].second);
  // An exterior short y is adjacent to every saturated center h at infinity.
  // If y = ±k ±h, an affine ordinary of the h,y host lies on a pivot,k secant.
  for(int a:sat)for(int c=0;c<20;c++)if(a!=c)block_pair(a,c);
  for(int k=0;k<(int)family.size();k++){auto [a,c]=family[k];array<int,9> U{};int t=0;
   for(int s:{0,v[a],negative[v[a]]})for(int z:{0,v[c],negative[v[c]]})U[t++]=tern[s][z];
   for(int x=1;x<729;x++)if(!deny[canonical[x]]){
    array<int,9>C{};bool good=true;for(int j=0;j<9;j++){C[j]=tern[x][U[j]];if(!C[j]||mark[canonical[C[j]]])good=false;}if(!good)continue;
    for(int f:{v[a],negative[v[a]]})for(int g:{v[c],negative[v[c]]}){int y=tern[x][tern[f][g]];if(y>x&&!deny[canonical[y]])options.push_back({k,x,y,C});}
   }
  }
  words=(options.size()+63)/64;Mask zero(words);group.assign(family.size(),zero);point.assign(729,zero);allpoint.assign(729,zero);negativepoint.assign(729,zero);
  for(auto& row:slot)row.assign(729,zero);
  for(int i=0;i<(int)options.size();i++){auto& o=options[i];setbit(group[o.id],i);auto [a,b]=family[o.id];
   for(int z:{o.first,o.second}){setbit(point[z],i);setbit(slot[a][z],i);setbit(slot[b][z],i);}
   for(int z:o.plane){setbit(allpoint[z],i);if(z!=o.first&&z!=o.second)setbit(negativepoint[z],i);}
  }
  array<Mask,20> on;for(auto& s:on)s=zero;
  for(int i=0;i<int(family.size());i++){auto [a,b]=family[i];merge_into(on[a],group[i]);merge_into(on[b],group[i]);}
  banpoint.assign(729,zero);
  for(int z=1;z<729;z++){
   auto& ban=banpoint[z];merge_into(ban,allpoint[negative[z]]);merge_into(ban,negativepoint[z]);
   for(size_t i=0;i<family.size();i++){
     auto [a,c]=family[i];if(canonical[z]==canonical[tern[v[a]][v[c]]]||canonical[z]==canonical[tern[v[a]][negative[v[c]]]])merge_into(ban,group[i]);}
   for(int t:v){merge_into(ban,point[tern[z][t]]);merge_into(ban,point[tern[z][negative[t]]]);}
   for(int a:sat)for(int h:{v[a],negative[v[a]]}){
    // The third affine point on the pivot,u line is −u. It cannot equal z±h.
    merge_into(ban,point[negative[tern[z][h]]]);int w=tern[z][h];for(int j=0;j<words;j++)ban[j]|=allpoint[w][j]&~on[a][j];}
  }
  banplane.assign(options.size(),zero);
  for(int i=0;i<(int)options.size();i++){auto& o=options[i];auto [a,b]=family[o.id];auto& ban=banplane[i];ban=group[o.id];
   for(int q:{canonical[tern[v[a]][v[b]]],canonical[tern[v[a]][negative[v[b]]]]}){merge_into(ban,point[q]);merge_into(ban,point[negative[q]]);}
   for(int z:{o.first,o.second}){merge_into(ban,slot[a][z]);merge_into(ban,slot[b][z]);}
   for(int z:o.plane)if(z!=o.first&&z!=o.second)merge_into(ban,allpoint[z]);
  }
 }
 void descend(const Mask& banned,const vector<int>&P,const vector<int>&hit,const Fam&used,const vector<int>&pat){
  if(pat.empty())return;auto& st=state(pat);
  for(int j:pat)if(patterns[j]==used){found=true;solution=path;coordinates=P;solvedPattern=j;return;}
  int best=0x7fffffff;const Mask* selected=nullptr;
  auto consider=[&](const Mask& m){int k=0;for(int i=0;i<words;i++){k+=__builtin_popcountll(m[i]&~banned[i]&~st.drop[i]);if(k>=best)break;}
   if(k<best){best=k;selected=&m;}return k!=0;};
  for(size_t i=0;i<P.size();i++)for(int a:matched)if(!(hit[i]&(1<<a))&&!consider(slot[a][P[i]])){++dead;return;}
  for(int i=int(family.size())-1;i>=0;i--)if(!used[i]&&st.common[i]&&!consider(group[i])){++dead;return;}
  if(!selected){
   int chosen=-1,mx=0;for(size_t j=0;j<family.size();j++)if(!used[j]&&st.available[j]&&!st.common[j]){
     int n=0;for(int i:pat)n+=patterns[i][j];n=min(n,int(pat.size())-n);if(n>mx){mx=n;chosen=j;}}
   if(chosen<0)throw runtime_error("no obligation");
   vector<int>A,B;for(int j:pat)(patterns[j][chosen]?A:B).push_back(j);
   descend(banned,P,hit,used,A);if(!found)descend(banned,P,hit,used,B);return;
  }
  for(int i=words-1;i>=0&&!found;i--){uint64_t t=(*selected)[i]&~banned[i]&~st.drop[i];while(t&&!found){int bit=__builtin_ctzll(t);t&=t-1;walk(64*i+bit,banned,P,hit,used,pat);}}
 }
 void walk(int num,const Mask& old,vector<int> P,vector<int> hit,Fam used,const vector<int>&prior){
  ++nodes;auto& o=options[num];int fam=o.id;vector<int>pat;for(int j:prior)if(patterns[j][fam])pat.push_back(j);if(pat.empty())return;
  auto [a,b]=family[fam];Mask banned=old;merge_into(banned,banplane[num]);used[fam]=1;
  for(int y:{o.first,o.second}){auto it=find(P.begin(),P.end(),y);if(it==P.end()){
    if(P.size()==18){++dead;return;}merge_into(banned,banpoint[y]);for(int u:P)merge_into(banned,point[negative[tern[y][u]]]);
    P.push_back(y);hit.push_back((1<<a)|(1<<b));
   }else hit[it-P.begin()]|=(1<<a)|(1<<b);
  }
  path.push_back(num);descend(banned,P,hit,used,pat);path.pop_back();
 }
 void run(int orbit,int start,int stop){
  vector<int>pat;for(size_t i=0;i<patterns.size();i++)pat.push_back(i);
  Mask blank(words);const auto&st=state(pat);int least=-1,domain=1000000000;
  for(size_t f=0;f<family.size();f++)if(st.common[f]){int n=0;for(auto val:group[f])n+=__builtin_popcountll(val);
   if(n<domain){domain=n;least=f;}}
  if(least<0)throw runtime_error("no common initial H pair");
  cout<<"start "<<orbit<<' '<<pat.size()<<' '<<options.size()<<' '<<least<<' '<<domain<<endl;
  if(start<0||start>domain)throw runtime_error("root out of range");
  int idx=0;for(int i=0;i<int(options.size())&&!found;i++)if(options[i].id==least){
   if(idx>=start&&idx<stop){uint64_t n=nodes,t=dead;walk(i,blank,{},{},Fam{},pat);
    cout<<"root "<<idx<<' '<<options[i].first<<' '<<options[i].second<<' '<<nodes-n<<' '<<dead-t<<' '<<found<<endl;}
   idx++;
  }
  if(found){
   cout<<"witness "<<solvedPattern;for(int v:coordinates)cout<<' '<<v;cout<<endl;
   for(int i:solution)cout<<"plane "<<options[i].id<<' '<<options[i].first<<' '<<options[i].second<<endl;
  }
 }
};
int main(int argc,char**argv){if(argc!=3)return 2;int first=stoi(argv[1]),stop=stoi(argv[2]);for(int a=0;a<729;a++)for(int b=0;b<729;b++)tern[a][b]=plusp(a,b);for(int a=0;a<729;a++){negative[a]=tern[a][a];canonical[a]=min(a,negative[a]);}
 int cid;array<int,20> v;while(cin>>cid){for(auto&x:v)cin>>x;array<array<int,4>,6> b;for(auto&q:b)for(int&x:q)cin>>x;
  int n;cin>>n;vector<pair<int,int>>E(n);for(auto &[a,c]:E)cin>>a>>c;
  cin>>n;vector<int>S(n);for(int&x:S)cin>>x;cin>>n;vector<int>F(n);for(int&x:F)cin>>x;
  cin>>n;vector<Audit::Fam>pat(n);for(auto&m:pat){int k;cin>>k;for(int j=0;j<k;j++){int x;cin>>x;m[x]=1;}}
  Audit g(v,b,E,S,F,pat);g.run(cid,first,stop);} }
