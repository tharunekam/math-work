#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Map=unordered_map<uint64_t,mpz_class>;
struct State{int tag,R,C,k,r,c;};
struct Transfer {
 int n,span,point,masks,stride,digitBits,ringBits;
 vector<int> weights,pop; vector<pair<int,int>> specials; mpz_class modulus;
 Transfer(int n_,const vector<int>& inner,int block,int eval):n(n_),span(block),point(eval),weights(n_){
  if(n<2||n>110||block<2||block>n||eval<0||eval>n)throw invalid_argument("domain");
  int radius=0;for(int d=1;d<n;d++){weights[d]=d<(int)inner.size()?inner[d]:d;if(weights[d]<0)throw invalid_argument("positive reference entries");if(weights[d]!=d){specials.emplace_back(d,weights[d]-d);radius=d;}}
  if(radius>6)throw invalid_argument("special band radius above 6");
  masks=1<<(radius+1);stride=n+2;pop.resize(masks);for(int i=1;i<masks;i++)pop[i]=1+pop[i&(i-1)];
  const int h=*max_element(weights.begin(),weights.end());mpz_class bound=1;
  for(int i=1;i<=n;i++)bound*=i*max(h,1);
  bound*=n*n;for(int i=0;i<(n-1)/span;i++)bound*=max(1,eval);
  digitBits=mpz_sizeinbase(bound.get_mpz_t(),2)+2;ringBits=digitBits*span;
  modulus=(mpz_class(1)<<ringBits)-point;
 }
 uint64_t key(const State&s)const{return (((((uint64_t(s.tag)*masks+s.R)*masks+s.C)*stride+s.k)*stride+s.r)*stride+s.c);}
 State unpack(uint64_t q)const{State s{};s.c=q%stride;q/=stride;s.r=q%stride;q/=stride;s.k=q%stride;q/=stride;s.C=q%masks;q/=masks;s.R=q%masks;s.tag=q/masks;return s;}
 void add(Map&m,const State&s,const mpz_class&v,int c)const{if(!c)return;auto& a=m[key(s)];if(c==1)a+=v;else if(c==-1)a-=v;else if(c>0)mpz_addmul_ui(a.get_mpz_t(),v.get_mpz_t(),c);else mpz_submul_ui(a.get_mpz_t(),v.get_mpz_t(),-c);}
 void reduce(mpz_class&v)const{
  if(v>=0&&v<modulus)return;
  if(!point){mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),ringBits);return;}
  mpz_class carry;mpz_fdiv_q_2exp(carry.get_mpz_t(),v.get_mpz_t(),ringBits);mpz_fdiv_r_2exp(v.get_mpz_t(),v.get_mpz_t(),ringBits);
  mpz_addmul_ui(v.get_mpz_t(),carry.get_mpz_t(),point);
  if(v<0)v+=modulus;else if(v>=modulus)v-=modulus;
  if(v<0||v>=modulus)mpz_mod(v.get_mpz_t(),v.get_mpz_t(),modulus.get_mpz_t());
 }
 pair<mpz_class,mpz_class> run(){
  Map start;start[0]=1;
  for(int i=0;i<n;i++){
   const int rem=n-1-i,x=i-n/2;Map middle,finish;
   for(const auto& [z,v]:start){if(v==0)continue;const State s=unpack(z);const int l=s.k+(s.tag==1)+pop[s.C]-pop[s.R];
    if(s.R&1){auto t=s;t.R^=1;add(middle,t,v,1);continue;}
    auto t=s;t.k++;add(middle,t,v,-x);t.r++;add(middle,t,v,1);
    if(l>s.c)add(middle,s,v,l-s.c);
    if(s.c){t=s;t.c--;add(middle,t,v,s.c*x);}
    for(auto[d,w]:specials)if(i+d<n&&!(s.C&(1<<d))){t=s;t.C|=1<<d;add(middle,t,v,w);}
    if(s.tag==0){t=s;t.tag=1;add(middle,t,v,1);}
   }
   start.clear();start.rehash(0);
   for(const auto& [z,v]:middle){if(v==0)continue;const State s=unpack(z);
    auto emit=[&](State t,int a){t.R>>=1;t.C>>=1;int l=t.k+(t.tag==1)+pop[t.C]-pop[t.R];
     if(t.r>t.k||t.c>l||t.k+(t.tag==1)+pop[t.C]>rem)return;add(finish,t,v,a);};
    if(s.C&1){auto t=s;t.C^=1;emit(t,1);continue;}
    emit(s,-x);auto t=s;t.c++;emit(t,1);
    if(s.k>s.r){t=s;t.k--;emit(t,s.k-s.r);}
    if(s.r){t=s;t.k--;t.r--;emit(t,s.r*x);}
    for(auto[d,w]:specials)if(i+d<n&&!(s.R&(1<<d))){t=s;t.R|=1<<d;emit(t,w);}
    if(s.tag==1){t=s;t.tag=2;emit(t,1);}
   }
   middle.clear();middle.rehash(0);for(auto it=finish.begin();it!=finish.end();){auto&[z,v]=*it;if(unpack(z).tag==1)mpz_mul_2exp(v.get_mpz_t(),v.get_mpz_t(),digitBits);reduce(v);if(v==0)it=finish.erase(it);else ++it;}
   start.swap(finish);
  }
  return {start[0],start[key({2,0,0,0,0,0})]};
 }
};
int main(int argc,char**argv){try{
 if(argc!=5)throw invalid_argument("usage: tagged N comma-separated-positive-bands block evaluation");
 int n=stoi(argv[1]),span=stoi(argv[3]),pt=stoi(argv[4]);vector<int> inner={0};string key;istringstream s(argv[2]);while(getline(s,key,','))if(key.size())inner.push_back(stoi(key));
 Transfer T(n,inner,span,pt);auto [per,packed]=T.run();cout<<per<<"\n";
 for(int i=0;i<span;i++){mpz_class digit;mpz_fdiv_r_2exp(digit.get_mpz_t(),packed.get_mpz_t(),T.digitBits);cout<<digit<<(i+1==span?'\n':' ');mpz_fdiv_q_2exp(packed.get_mpz_t(),packed.get_mpz_t(),T.digitBits);}if(packed)throw runtime_error("packing range");
}catch(const exception&e){cerr<<e.what()<<'\n';return 1;}}
