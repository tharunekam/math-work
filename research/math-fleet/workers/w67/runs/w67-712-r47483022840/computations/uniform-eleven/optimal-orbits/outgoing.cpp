// Exact outgoing-neighbourhood optimizer for ordinary eleven-colour templates.
// Input lexicographic 165-character edge words, output masks use colex order.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=11, K=1<<N, ALL=K-1;
int bit(int i){return 1<<i;}
int first(int s){return __builtin_ctz((unsigned)s);}
int size_of(int s){return __builtin_popcount((unsigned)s);}
void need(bool ok){if(!ok) throw runtime_error("invalid input or proof invariant");}
struct Family{
 bool E[N][N][N]{};
 int degree[N]{}, common[N][N]{}, conflict[N][N]{}, n_edges=0;
 string mask="0";
 Family(const string &s){
  need(s.size()==165); int t=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++,t++){
   need(s[t]=='0'||s[t]=='1'); if(s[t]=='0')continue;
   int a[3]{i,j,k};do {E[a[0]][a[1]][a[2]]=true;conflict[a[0]][a[1]]|=bit(a[2]);common[a[0]][a[1]]++;}while(next_permutation(a,a+3));
   degree[i]++;degree[j]++;degree[k]++;n_edges++;
  }
  for(int k=N-1;k>=2;k--)for(int j=k-1;j>=1;j--)for(int i=j-1;i>=0;i--){
   int carry=E[i][j][k];for(auto d=mask.rbegin();d!=mask.rend();++d){
    int digit=2*(*d-'0')+carry;*d='0'+digit%10;carry=digit/10;}
   if(carry)mask.insert(mask.begin(),'0'+carry);
  }
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)for(int l=k+1;l<N;l++)
   need(!(E[i][j][k]&&E[i][j][l]&&E[i][k][l]&&E[j][k][l]));
 }
 long long automorphisms() const {
  array<int,N> perm{};perm.fill(-1); int eligible[N]{};
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){
   if(degree[i]!=degree[j])continue;
   array<pair<int,int>,N> a,b;
   for(int k=0;k<N;k++){a[k]={degree[k],common[i][k]};b[k]={degree[k],common[j][k]};}
   sort(a.begin(),a.end());sort(b.begin(),b.end());if(a==b)eligible[i]|=bit(j);
  }
  auto recurse=[&](auto&& self,int remaining,int used)->long long{
   if(!remaining)return 1;
   int root=-1,choices=0,bn=N+1;
   for(int q=remaining;q;q&=q-1){
    int i=first(q), avail=eligible[i]&~used;
    for(int a=avail;a;a&=a-1){int j=first(a);
     for(int k=0;k<N;k++)if(perm[k]>=0){
      if(common[i][k]!=common[j][perm[k]]){avail&=~bit(j);break;}
      for(int l=0;l<k;l++)if(perm[l]>=0&&E[i][k][l]!=E[j][perm[k]][perm[l]]){avail&=~bit(j);break;}
     }
    }
    int count=size_of(avail); if(!count)return 0;
    if(count<bn){bn=count;root=i;choices=avail;}
   }
   long long answer=0;
   for(int a=choices;a;a&=a-1){int j=first(a);perm[root]=j;
    answer+=self(self,remaining^bit(root),used|bit(j));perm[root]=-1;}
   return answer;
  };
  return recurse(recurse,ALL,0);
 }
};
struct Optimizer{
 const Family &F;
 array<array<unsigned char,K>,N> independent{}, alpha{};
 array<vector<pair<int,int>>,N> blocks;
 int best=0,selected[N]{}, witness[N]{};
 long long nodes=0;
 Optimizer(const Family &f):F(f){
  for(int i=0;i<N;i++){
   independent[i][0]=1;
   for(int m=1;m<K;m++){
    if(m&bit(i))continue;
    int j=first(m), lower=m^bit(j);
    independent[i][m]=independent[i][lower]&&!(F.conflict[i][j]&lower);
    alpha[i][m]=max((int)alpha[i][lower],1+(int)alpha[i][lower&~F.conflict[i][j]]);
    if(!independent[i][m])continue;
    int blocked=m;for(int s=m;s;s&=s-1)blocked|=F.conflict[i][first(s)];
    blocks[i].push_back({m,blocked});
   }
   sort(blocks[i].begin(),blocks[i].end(),[](auto a,auto b){
    return size_of(a.first)!=size_of(b.first)?size_of(a.first)>size_of(b.first):a.first<b.first;});
  }
 }
 // Every remaining mandatory two-cycle costs one unit of an endpoint's local optimum.
 int deficit_bound(int remaining,const array<int,N>&av) const{
  int used=0,loss=0;
  for(int rr=remaining;rr;rr&=rr-1){int i=first(rr);
   if(bit(i)&used)continue;
   for(int s=av[i]&remaining&~used;s;s&=s-1){int j=first(s);
    if(j<=i||!(av[j]&bit(i)))continue;
    if(alpha[i][av[i]^bit(j)]<alpha[i][av[i]]&&alpha[j][av[j]^bit(i)]<alpha[j][av[j]]){
     used|=bit(i)|bit(j);++loss;break;
    }
   }
  }
  return loss;
 }
 void solve(int remaining,const array<int,N>&av,int score){
  ++nodes;
  if(!remaining){
   if(score>best){best=score;copy(selected,selected+N,witness);}
   return;
  }
  int upper=score;
  for(int a=remaining;a;a&=a-1){int i=first(a);upper+=alpha[i][av[i]];}
  if(upper<=best)return;
  if(upper-deficit_bound(remaining,av)<=best)return;
  // Pick the row with fewest maximal admissible independent sets.
  int root=-1,ways=100000,small=-1;
  for(int a=remaining;a;a&=a-1){int i=first(a),card=0;
   for(auto [s,blocked]:blocks[i]){
    if(size_of(s)+upper-alpha[i][av[i]]<=best)break;
    if(!(s&~av[i])&&!(av[i]&~blocked))++card;
    if(card>ways)break;
   }
   if(!card && av[i])return;
   if(card<ways||(card==ways&&size_of(av[i])>small)){ways=card;root=i;small=size_of(av[i]);}
  }
  int next=remaining^bit(root);
  struct Opt{int s,ub;};
  vector<Opt> possible;
  if(!av[root])possible.push_back({0,upper});
  for(auto [s,blocked]:blocks[root]){
   int ub=upper-alpha[root][av[root]]+size_of(s); if(ub<=best)break;
   if(s&~av[root] || (av[root]&~blocked))continue;
   for(int a=next&s;a;a&=a-1){int j=first(a);
    ub-=alpha[j][av[j]]-alpha[j][av[j]&~bit(root)];}
   if(ub>best)possible.push_back({s,ub});
  }
  stable_sort(possible.begin(),possible.end(),[](auto a,auto b){return a.ub>b.ub;});
  for(auto option:possible){
   if(option.ub<=best)break;
   auto updated=av;int s=option.s;
   for(int a=next&s;a;a&=a-1)updated[first(a)]&=~bit(root);
   selected[root]=s;solve(next,updated,score+size_of(s));
  }
 }
 void run(){
  array<int,N> av;
  for(int i=0;i<N;i++)av[i]=ALL^bit(i);
  solve(ALL,av,0);
  int count=0;for(int i=0;i<N;i++){
   need(!(witness[i]&bit(i))&&independent[i][witness[i]]);
   count+=size_of(witness[i]);
   for(int j=0;j<i;j++)need(!((witness[i]&bit(j))&&(witness[j]&bit(i))));
  }
  need(count==best);
 }
};
int main(int argc,char**argv){
 int lo=argc>1?stoi(argv[1]):0,hi=argc>2?stoi(argv[2]):2772;
 string group,s;int id,idx=0;
 while(cin>>group>>id>>s){
  int current=idx++;if(current<lo||current>=hi)continue;
  Family f(s);need(f.n_edges==stoi(group.substr(4)));
  Optimizer o(f);o.run();
  cout<<current<<'\t'<<f.n_edges<<'\t'<<id<<'\t'<<f.mask<<'\t'<<f.automorphisms()<<'\t'<<o.best<<'\t'<<(6*f.n_edges+3*o.best)<<'\t';
  for(int i=0;i<N;i++){if(i)cout<<',';cout<<o.witness[i];}
  cout<<'\t'<<o.nodes<<'\n';
 }
}
