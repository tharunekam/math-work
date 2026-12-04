#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using namespace std;
struct P{int x=-1,y=0;};
using Q=array<mpq_class,2>;
vector<Q> seeds(string name){ifstream f(name);string l;vector<Q> v;while(getline(f,l)){istringstream z(l);int h;Q a;z>>h>>a[0]>>a[1];if(!z)throw runtime_error("invalid point");v.push_back(a);}return v;}
bool prime(int p){for(int d=2;d*d<=p;d++)if(p%d==0)return false;return p>1;}
struct Field{
 int p;vector<int> inv;
 explicit Field(int pp):p(pp),inv(p){inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-int64_t(p/i)*inv[p%i]%p;}
 int mod(int64_t x)const{int a=x%p;return a<0?a+p:a;}
 int cb(int a)const{return int64_t(a)*a%p*a%p;}
 int reduce(const mpq_class& q)const{return mpz_fdiv_ui(q.get_num_mpz_t(),p)*uint64_t(inv[mpz_fdiv_ui(q.get_den_mpz_t(),p)])%p;}
 P plus(P a,P b)const{
  if(a.x<0)return b;if(b.x<0)return a;if(a.x==b.x&&(a.y+b.y)%p==0)return {};
  int t=a.x==b.x?3LL*a.x*a.x%p*inv[2*a.y%p]%p:mod(int64_t(b.y-a.y)*inv[mod(b.x-a.x)]);
  int x=mod(int64_t(t)*t-a.x-b.x);return{x,mod(int64_t(t)*(a.x-x)-a.y)};
 }
 vector<int> ratios(const vector<Q>& g,const mpz_class& d,int lo,int hi)const{
  vector<int> out;int k=36*mpz_fdiv_ui(d.get_mpz_t(),p)%p;
  for(auto&a:g){P t=mpz_divisible_ui_p(a[0].get_den_mpz_t(),p)?P{}:P{reduce(a[0]),reduce(a[1])},w=t,step=plus(t,t);
   for(int n=1;n<=hi;n+=2,w=plus(w,step))if(n>=lo){int A=w.x<0?p-1:mod(k+w.y),B=w.x<0?1:mod(k-w.y);out.push_back(B?cb(A*inv[B]%p):p);}
  }return out;
 }
};
struct Local{vector<int> left;vector<uint64_t> bits;};
int main(int argc,char**argv){
 if(argc!=7)return 1;const auto A=seeds(argv[1]),B=seeds(argv[2]);int lo=stoi(argv[3]),hi=stoi(argv[4]),count=stoi(argv[6]);
 if(lo<1 || hi<lo || !(lo&1) || !(hi&1))return 2;mpz_class D(argv[5]),da("349043376293530"),db("137006962414679910");
 int per=(hi-lo)/2+1,N=A.size()*per,M=2*B.size()*per,words=(M+63)/64;vector<Local> local;
 for(int p=7;int(local.size())<count;p+=6)if(prime(p)&&mpz_fdiv_ui(D.get_mpz_t(),p)&&mpz_fdiv_ui(da.get_mpz_t(),p)&&mpz_fdiv_ui(db.get_mpz_t(),p)){
  Field f(p);Local v;v.left=f.ratios(A,da,lo,hi);auto right=f.ratios(B,db,lo,hi);vector<int> valid(p),distinct(p+1);int md=mpz_fdiv_ui(D.get_mpz_t(),p);for(int j=0;j<p;j++)valid[md*f.cb(j)%p]=1;
  for(int x:v.left)distinct[x]=1;v.bits.assign((p+1)*words,0);
  for(int x=0;x<=p;x++)if(distinct[x])for(size_t j=0;j<right.size();j++){
   int y=right[j];int an=x==p?1:x,ad=x==p?0:1,bn=y==p?1:y,bd=y==p?0:1;
   for(int s=0;s<2;s++){if(valid[(an*bn+ad*bd)%p]){int k=2*j+s;v.bits[x*words+k/64]|=uint64_t(1)<<(k%64);}swap(bn,bd);}
  }local.push_back(move(v));
 }
 uint64_t hits=0;vector<const uint64_t*> masks(count);
 for(int i=0;i<N;i++){for(int k=0;k<count;k++)masks[k]=&local[k].bits[local[k].left[i]*words];
  for(int w=0;w<words;w++){uint64_t v=masks[0][w];for(int k=1;v&&k<count;k++)v&=masks[k][w];while(v){int j=64*w+std::countr_zero(v);v&=v-1;int t=j/2;cout<<i/per<<' '<<lo+2*(i%per)<<' '<<t/per<<' '<<lo+2*(t%per)<<' '<<(j&1)<<'\n';hits++;}}
 }
 cerr<<"rays "<<A.size()<<" "<<B.size()<<" all odd multiples "<<lo<<" through "<<hi<<" signed chambers allowed, orientations modulo simultaneous inversion, nominal exact products "<<uint64_t(N)*M<<" good primes "<<count<<" remaining "<<hits<<'\n';
}
