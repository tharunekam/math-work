#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Mask=int;
using Family=vector<Mask>;
using Group=array<int,12>;
using Count=uint64_t;
constexpr int nTypes=592;
int pop(int x){return __builtin_popcount(static_cast<unsigned>(x));}
int transport(int b,const Group&f){int v=0;for(int i=0;i<12;i++)if((b>>i)&1)v|=1<<f[i];return v;}
map<int,Count> calculated,weighted;
array<vector<int>,6> ids;
vector<int> all;
vector<Group> group;
using Bits=bitset<nTypes>;
Bits withSize[6];
array<Bits,nTypes> afterCompatible;
array<vector<vector<int>>,6> groupFor;
void initialize(){
  for(int i=0;i<4096;i++){
    int s=pop(i);
    if(s<3||s>5||(i&(i>>1)&1365)!=0)continue;
    all.push_back(i);
    withSize[s].set(all.size()-1);ids[s].push_back(i);
  }
  assert(all.size()==nTypes);
  for(int a=0;a<nTypes;a++)for(int b=a+1;b<nTypes;b++)if(pop(all[a]&all[b])<=1)afterCompatible[a].set(b);
  array<int,6> p={0,1,2,3,4,5};
  do{for(int n=0;n<64;n++){Group row{};
    for(int q=0;q<12;q++)row[q]=2*p[q/2]+(((n>>(q/2))&1)^(q%2));
    group.push_back(row);
  }}while(next_permutation(p.begin(),p.end()));
  assert(group.size()==46080);
  for(int s=3;s<=5;s++){groupFor[s].resize(4096);for(int g=0;g<int(group.size());g++)groupFor[s][transport(ids[s].front(),group[g])].push_back(g);}
}
Count countProfile(const vector<int>&sizes,int pos,const Bits&allowed){
  if(pos==int(sizes.size()))return 1;
  Bits current=allowed&withSize[sizes[pos]];
  if(pos+1==int(sizes.size()))return current.count();
  Count total=0;
  for(size_t i=current._Find_first();i<current.size();i=current._Find_next(i)){
    Bits next=allowed;
    // Blocks of a given size are in strictly increasing mask order. Different
    // sizes impose no ordering of their numeric masks.
    for(size_t k=next._Find_first();k<next.size();k=next._Find_next(k))
      if(k==i||pop(all[k]&all[i])>1||(pop(all[i])==pop(all[k])&&k<i))next.reset(k);
    total+=countProfile(sizes,pos+1,next);
  }
  return total;
}
Count quickCount(const vector<int>&sizes,int pos,const Bits&allowed){
  Bits current=allowed&withSize[sizes[pos]];
  if(pos+1==int(sizes.size()))return current.count();
  Count total=0;
  for(size_t i=current._Find_first();i<current.size();i=current._Find_next(i))
    total+=quickCount(sizes,pos+1,allowed&afterCompatible[i]);
  return total;
}
void checkColor(const Family&f,int pi,const vector<int>&c){
  Family large;vector<int> color;
  for(int q=0;q<6;q++){large.push_back(4096|(3<<(2*q)));color.push_back((4*q+1)%13);}
  for(int i=0;i<int(f.size());i++){large.push_back(transport(f[i],group.at(pi)));color.push_back(c.at(i));}
  Family blocks=large;
  for(int j=0;j<13;j++)for(int i=0;i<j;i++){
    int m=(1<<i)|(1<<j);int owners=0;for(int b:large)if((m&b)==m)owners++;
    assert(owners<=1);
    if(owners==0){blocks.push_back(m);color.push_back((i+j)%13);}
  }
  assert(blocks.size()>=55);
  for(size_t i=0;i<blocks.size();i++){
    assert(0<=color[i]&&color[i]<13);
    for(size_t j=0;j<i;j++)assert(!(blocks[i]&blocks[j])||color[i]!=color[j]);
  }
}
int main(){
 initialize();
 set<Family> keys;
 for(int d=1;d<=5;d++){
  ifstream in("pencil-colorings-"+to_string(d)+".tsv");assert(in);string row;
  while(getline(in,row)){
    istringstream line(row);Family f(d);vector<int> colors(d);
    for(int&b:f)assert(line>>b);
    int pi;assert(line>>pi);for(int&c:colors)assert(line>>c);
    assert(keys.insert(f).second);
    checkColor(f,pi,colors);
    int size=pop(f.front()),profile=0;
    for(int x:f)profile=10*profile+pop(x);
    assert(f.front()==ids[size].front());
    Count stab=0;set<int> setF(f.begin(),f.end());
    for(int y:f)if(pop(y)==size){
      for(int g:groupFor[size][y]){
        Group inverse{};for(int i=0;i<12;i++)inverse[group[g][i]]=i;
        Family alternative;for(int x:f)alternative.push_back(transport(x,inverse));
        sort(alternative.begin(),alternative.end(),[](int a,int b){return pair(pop(a),a)<pair(pop(b),b);});
        assert(!(alternative<f));
        bool fixes=true;for(int x:f)if(!setF.count(transport(x,group[g]))){fixes=false;break;}
        if(fixes)stab++;
      }
    }
    assert(stab&&46080%stab==0);weighted[profile]+=46080/stab;
  }
 }
 set<int> expected={3,4,5,33,34,35,44,333,334,3333,3334,33333};
 for(auto [p,orbit]:weighted){assert(expected.erase(p)==1);
  vector<int> sizes;for(int x=p;x;x/=10)sizes.insert(sizes.begin(),x%10);
  Bits allBits;allBits.set();
  Count labeled;if(sizes.front()==sizes.back())labeled=quickCount(sizes,0,allBits);
  else labeled=countProfile(sizes,0,allBits);
  cout<<"profile="<<p<<" direct="<<labeled<<" orbit_sum="<<orbit<<endl;assert(labeled==orbit);
 }
 assert(expected.empty());
 cout<<"positive_models="<<keys.size()<<" all covered profiles="<<weighted.size()<<endl;
}
