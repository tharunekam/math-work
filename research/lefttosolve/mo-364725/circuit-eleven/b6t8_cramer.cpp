// Twelve physical chambers, binary support six and ternary support eight.
// Anchor the complete order-eight determinant-three square on seven varying vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Vec=array<int,8>;
using Mat=array<Vec,8>;
int incidence(int row,int col){
 int d=row^col;
 if(popcount(unsigned(d))!=1 || (row&col)!=row)return 0;
 return popcount(unsigned(col&(d-1)))%2?-1:1;
}
long long det(Mat m){
 long long a[8][8];for(int i=0;i<8;i++)for(int j=0;j<8;j++)a[i][j]=m[i][j];
 int sign=1;long long prev=1;
 for(int k=0;k<7;k++){int l=k;while(l<8&&!a[l][k])l++;if(l==8)return 0;
  if(l!=k){for(int j=0;j<8;j++)swap(a[l][j],a[k][j]);sign=-sign;}
  for(int i=k+1;i<8;i++)for(int j=k+1;j<8;j++){
   long long n=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(n%prev)throw logic_error("Bareiss division");a[i][j]=n/prev;
  }prev=a[k][k];
 }return sign*a[7][7];
}
struct Term{int mask;Vec c;};
struct Search{
 Vec row,top;int k;vector<Term> visible,hidden;vector<pair<int,int>> choice;
 array<long long,13> exactRanks{};
 long long tuples=0,weight=0,wide=0,adjacent=0;array<long long,13> ranks{};
 Search(Vec R,Vec T,int core):row(R),top(T){
  for(auto&x:row)x|=core;for(auto&x:top)x|=core;k=popcount(unsigned(top[0]));
  Mat d{};for(int i=0;i<8;i++)for(int j=0;j<8;j++)d[i][j]=incidence(row[i],top[j]);
  auto denominator=det(d);if(abs(denominator)!=3)throw logic_error("core is not a first three");
  for(int t=0;t<1024;t++)if(popcount(unsigned(t))==k && find(top.begin(),top.end(),t)==top.end()){
   Term v{t,{}};bool nonzero=false;
   for(int j=0;j<8;j++){Mat m=d;for(int i=0;i<8;i++)m[i][j]=incidence(row[i],t);
    v.c[j]=-3*det(m)/denominator;nonzero|=v.c[j]!=0;if(abs(v.c[j])>3)throw logic_error("order-eight bound");
   }(nonzero?visible:hidden).push_back(v);
  }
 }
 void terminal(Vec c){
  tuples++;int h5=-1,h7=-1,odd=0;
  for(int j=0;j<8;j++){int a=abs(c[j]);if(a!=2&&a!=4&&a!=5&&a!=7&&a!=8)return;
   odd+=a%2;if(a==5)h5=j;if(a==7)h7=j;}
  if(odd!=2||h5<0||h7<0)return;weight++;
  int join=0,meet=1023;for(auto t:top){join|=t;meet&=t;}for(auto [t,s]:choice){join|=t;meet&=t;}if((join^meet)!=1023)return;wide++;
  if(popcount(unsigned(top[h5]^top[h7]))!=2)return;adjacent++;
  array<int,1024> scores{};array<unsigned,1024> masks{},pivots{};
  auto add=[&](int t,int j,int v){int i=0;for(int bits=t;bits;bits&=bits-1,i++){int r=t^(bits&-bits);scores[r]+=(i%2?-v:v);masks[r]|=1u<<j;}};
  for(int j=0;j<8;j++)add(top[j],j,c[j]);for(int j=0;j<4;j++)add(choice[j].first,j+8,3*choice[j].second);
  // All 11-minors have magnitude < 1,000,003 by Hadamard: row degree <=10 and 10^(11/2)<1,000,003.
  // The exhibited nonzero integral kernel vector gives rank <=11, so this prime detects rational rank exactly.
  constexpr int prime=1000003;array<array<int,12>,12> big{};int exact=0;
  for(int r=0;r<1024;r++)if(masks[r] && !scores[r]){
   array<int,12> a{};for(int j=0;j<12;j++){int t=j<8?top[j]:choice[j-8].first;a[j]=(incidence(r,t)+prime)%prime;}
   for(int j=0;j<12;j++)if(a[j]){if(!big[j][j]){big[j]=a;exact++;break;}int v=a[j],w=big[j][j];for(int l=j;l<12;l++)a[l]=int(((long long)a[l]*w-(long long)big[j][l]*v)%prime+prime)%prime;}
  }exactRanks[exact]++;if(exact>=11)throw logic_error("rational rank eleven");
  int rank=0;for(int r=0;r<1024;r++)if(!scores[r]){unsigned v=masks[r];while(v){int j=countr_zero(v);if(pivots[j])v^=pivots[j];else{pivots[j]=v;rank++;break;}}}
  ranks[rank]++;if(rank>=11){cout<<"witness";for(auto x:top)cout<<" "<<x;for(auto [x,s]:choice)cout<<" "<<x;cout<<" coeff";for(auto v:c)cout<<" "<<v;for(auto [x,s]:choice)cout<<" "<<3*s;cout<<endl;}
 }
 void collect(int i,int want,int withHidden,Vec c){
  if(!want){
   if(withHidden){for(auto const& v:hidden){choice.emplace_back(v.mask,1);terminal(c);choice.pop_back();choice.emplace_back(v.mask,-1);terminal(c);choice.pop_back();}}
   else terminal(c);return;
  }
  for(int j=i;j<=int(visible.size())-want;j++)for(int e: {1,-1}){
   if(choice.empty()&&e<0)continue;auto v=visible[j];auto n=c;for(int l=0;l<8;l++)n[l]+=e*v.c[l];
   choice.emplace_back(v.mask,e);collect(j+1,want-1,withHidden,n);choice.pop_back();
  }
 }
 void run(int variant,int core){collect(0,4,0,{});collect(0,3,1,{});
  cout<<"variant "<<variant<<" core "<<core<<" visible "<<visible.size()<<" invisible "<<hidden.size()<<" tuples "<<tuples<<" weights "<<weight<<" width10 "<<wide<<" adjacent "<<adjacent<<" rank_hist";for(auto a:ranks)cout<<" "<<a;cout<<" rational_rank_hist";for(auto a:exactRanks)cout<<" "<<a;cout<<endl;
 }
};
int main(){
 Vec r={41,49,52,74,82,84,100,104},t={116,53,57,86,90,105,106,108};
 for(int side=0;side<2;side++){for(int core=0;core<=3;core++){int f=((1<<core)-1)<<7;Search s(r,t,f);s.run(side,core);}if(side==0){auto x=r;r=t;t=x;for(auto& y:r)y^=127;for(auto& y:t)y^=127;}}
}
