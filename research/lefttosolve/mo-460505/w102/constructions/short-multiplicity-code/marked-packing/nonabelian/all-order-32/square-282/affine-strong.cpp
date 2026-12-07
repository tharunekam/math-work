// Independent original-coordinate matching audit; no signed-crossing inference and no symmetry quotient.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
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
 int words; uint64_t nodes=0,dead=0; bool found=false;
 vector<int>sat,matched;
 Audit(array<int,20> input,array<array<int,4>,6>b,vector<pair<int,int>> families,vector<int> full,vector<int>known) : v(input),family(families),sat(full),matched(known){
  bool deny[729]={},mark[729]={};
  for(int x:v)mark[x]=deny[x]=true;
  auto block_pair=[&](int a,int c){for(int s:{v[c],negative[v[c]]})deny[canonical[tern[v[a]][s]]]=true;};
  for(auto& B:b)for(int a:B)for(int c:B)if(a<c)block_pair(a,c);
  for(auto [a,c]:family)block_pair(a,c);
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
   for(int t:v){merge_into(ban,point[tern[z][t]]);merge_into(ban,point[tern[z][negative[t]]]);}
   for(int a:sat)for(int h:{v[a],negative[v[a]]}){
    // The third affine point on the pivot,u line is −u. It cannot equal z±h.
    merge_into(ban,point[negative[tern[z][h]]]);int w=tern[z][h];for(int j=0;j<words;j++)ban[j]|=allpoint[w][j]&~on[a][j];}
  }
  banplane.assign(options.size(),zero);
  for(int i=0;i<(int)options.size();i++){auto& o=options[i];auto [a,b]=family[o.id];auto& ban=banplane[i];ban=group[o.id];
   for(int z:{o.first,o.second}){merge_into(ban,slot[a][z]);merge_into(ban,slot[b][z]);}
   for(int z:o.plane)if(z!=o.first&&z!=o.second)merge_into(ban,allpoint[z]);
  }
 }
 void walk(int num,const Mask& old,vector<int> P,vector<int> hit,uint64_t used){
  ++nodes;auto& o=options[num];int fam=o.id;auto [a,b]=family[fam];Mask banned=old;merge_into(banned,banplane[num]);used|=1ULL<<fam;
  for(int y:{o.first,o.second}){auto it=find(P.begin(),P.end(),y);if(it==P.end()){
    if(P.size()==18){++dead;return;}merge_into(banned,banpoint[y]);for(int u:P)merge_into(banned,point[negative[tern[y][u]]]);
    P.push_back(y);hit.push_back((1<<a)|(1<<b));
   }else hit[it-P.begin()]|=(1<<a)|(1<<b);
  }
  if(__builtin_popcountll(used)==int(family.size())){found=true;return;}
  int best=0x7fffffff;const Mask* selected=nullptr;
  auto consider=[&](const Mask& m){int k=0;for(int i=0;i<words;i++)k+=__builtin_popcountll(m[i]&~banned[i]);if(k<best){best=k;selected=&m;}return k!=0;};
  for(size_t i=0;i<P.size();i++)for(int a:matched)if(!(hit[i]&(1<<a))&&!consider(slot[a][P[i]])){++dead;return;}
  for(int i=int(family.size())-1;i>=0;i--)if(!(used>>i&1)&&!consider(group[i])){++dead;return;}
  for(int i=words-1;i>=0&&!found;i--){uint64_t t=(*selected)[i]&~banned[i];while(t&&!found){int bit=__builtin_ctzll(t);t&=t-1;walk(64*i+bit,banned,P,hit,used);}}
 }
 void run(int orbit){int select=0;for(int i=0;i<int(family.size());i++){auto size=[&](int j){int n=0;for(auto t:group[j])n+=__builtin_popcountll(t);return n;};if(size(i)<size(select))select=i;}
  Mask empty(words);int roots=0;for(int i=0;i<(int)options.size();i++)if(options[i].id==select){roots++;walk(i,empty,{},{},0);if(found)break;}
  cout<<orbit<<" options "<<options.size()<<" chosen-family "<<select<<" oriented-roots "<<roots<<" nodes "<<nodes<<" terminals "<<dead<<" found "<<found<<endl;
 }
};
int main(){for(int a=0;a<729;a++)for(int b=0;b<729;b++)tern[a][b]=plusp(a,b);for(int a=0;a<729;a++){negative[a]=tern[a][a];canonical[a]=min(a,negative[a]);}
 int n;array<int,20> v;while(cin>>n){for(auto&x:v)cin>>x;array<array<int,4>,6> b;for(auto&Q:b)for(int&v:Q)cin>>v;
  int NF;cin>>NF;if(NF>=64)throw runtime_error("more than 63 compulsory matching edges");
  vector<pair<int,int>>E(NF);for(auto &[a,c]:E)cin>>a>>c;int w;cin>>w;vector<int>S(w);for(int&y:S)cin>>y;
  cin>>w;vector<int>F(w);for(int&y:F)cin>>y;Audit g(v,b,E,S,F);g.run(n);} }
