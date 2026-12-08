#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

// Canonical augmentation of transversals of the twelve-point perfect matching.
// Permutations send the six pairs to the six pairs and may flip either endpoint.
using Family=vector<int>;
constexpr int palette=8191;
int card(int m){return __builtin_popcount(static_cast<unsigned>(m));}
int cost(int m){int n=card(m);return n*(n-1)/2-1;}
vector<int> ids;
array<int,4096> indexOf;
vector<array<unsigned char,12>> perms;
vector<unsigned short> action;
vector<vector<int>> toFirst;
array<int,6> minMask={0,0,0,21,85,341};
void prepare(){
  indexOf.fill(-1);
  for(int m=1;m<4096;++m){
    if(card(m)<3||card(m)>5)continue;
    bool ok=true;for(int j=0;j<6;++j)if((m&(3<<(2*j)))==(3<<(2*j)))ok=false;
    if(ok){indexOf[m]=int(ids.size());ids.push_back(m);}
  }
  array<int,6> pair={0,1,2,3,4,5};
  do{for(int flips=0;flips<64;++flips){
    array<unsigned char,12> map{};
    for(int j=0;j<6;++j)for(int t=0;t<2;++t)map[2*j+t]=2*pair[j]+(t^((flips>>j)&1));
    perms.push_back(map);
  }}while(next_permutation(pair.begin(),pair.end()));
  action.resize(perms.size()*ids.size());
  toFirst.resize(ids.size());
  for(int pi=0;pi<int(perms.size());++pi){
    for(int i=0;i<int(ids.size());++i){
      int m=ids[i],r=0;
      for(;m;m&=m-1)r|=1<<perms[pi][__builtin_ctz(static_cast<unsigned>(m))];
      action[pi*ids.size()+i]=r;
      if(r==minMask[card(ids[i])])toFirst[i].push_back(pi);
    }
  }
}
Family canonical(const Family &f){
  int size=6;for(int x:f)size=min(size,card(x));
  Family best;
  for(int x:f)if(card(x)==size){
    for(int pi:toFirst[indexOf[x]]){
      Family row;for(int y:f)row.push_back(action[pi*ids.size()+indexOf[y]]);
      sort(row.begin(),row.end(),[](int a,int b){return pair(card(a),a)<pair(card(b),b);});
      if(best.empty()||row<best)best=move(row);
    }
  }return best;
}
// The canonical order is by cardinality and then mask. For a fixed profile
// lexicographic comparison of equal-position masks realizes exactly that order.
int outerSum(int m){int s=0;for(int i=0;i<12;++i)if(m&(1<<i))s+=i;return s%13;}
bool assign(const Family &extra,int k,array<int,13>&used,vector<int>&colors){
  if(k==int(extra.size()))return true;
  int m=extra[k],ban=0;for(int q=m;q;q&=q-1)ban|=used[__builtin_ctz((unsigned)q)];
  int available=palette&~ban;
  for(;available;available&=available-1){
    int bit=available&-available;for(int q=m;q;q&=q-1)used[__builtin_ctz((unsigned)q)]|=bit;
    colors[k]=__builtin_ctz((unsigned)bit);
    if(assign(extra,k+1,used,colors))return true;
    for(int q=m;q;q&=q-1)used[__builtin_ctz((unsigned)q)]^=bit;
  }
  return false;
}
bool trial(const Family&orig,int pi,vector<int>&result){
  Family extra;for(int y:orig)extra.push_back(action[pi*ids.size()+indexOf[y]]);
  array<int,13> used{};
  for(int j=0;j<6;++j){
    int m=3<<(2*j),color=outerSum(m),bit=1<<color;
    used[2*j]|=bit;used[2*j+1]|=bit;used[12]|=bit;
  }
  for(int j=0;j<12;++j)for(int i=0;i<j;++i){
    if(i/2==j/2)continue;
    int m=(1<<i)|(1<<j);bool covered=false;for(int a:extra)if((m&a)==m){covered=true;break;}
    if(!covered){int bit=1<<((i+j)%13);used[i]|=bit;used[j]|=bit;}
  }
  result.assign(orig.size(),-1);
  return assign(extra,0,used,result);
}
int main(int argc,char**argv){
  prepare();set<Family> layer={{}};
  int maximum=argc>1?stoi(argv[1]):5;
  for(int k=1;k<=maximum;k++){
    set<Family> next;int64_t ex=0;for(auto &f:layer){
      int used=0;for(int x:f)used+=cost(x);
      for(int z:ids){
        if(cost(z)+used>11||(!f.empty()&&card(z)<card(f.back())))continue;
        if(any_of(f.begin(),f.end(),[&](int x){return card(x&z)>1;}))continue;
        Family nf=f;nf.push_back(z);next.insert(canonical(nf));ex++;
      }
    }
    map<int,int>profile;int worst=0,missing=0;
    ofstream out("pencil-colorings-"+to_string(k)+".tsv");
    for(auto &f:next){int w=0;for(int x:f)w=w*10+card(x);profile[w]++;
      vector<int> colors;int pi=0;for(;pi<int(perms.size());++pi)if(trial(f,pi,colors))break;
      if(pi==int(perms.size()))missing++;
      worst=max(worst,pi);
      for(auto x:f)out<<x<<' ';out<<'\t'<<pi<<'\t';for(int c:colors)out<<c<<' ';out<<'\n';
    }
    cout<<"extras="<<k<<" candidates="<<ex<<" classes="<<next.size()<<" uncolored="<<missing<<" max_permutation="<<worst<<" profiles=";
    for(auto [x,c]:profile)cout<<x<<':'<<c<<' ';cout<<endl;layer.swap(next);
  }
}
