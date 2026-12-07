#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

static constexpr int N=19683;
static int addtab[243][243],opposite[N],point[N],pow3[10];
static vector<vector<short>> projections[9];

int sum(int a,int b){return addtab[a%81][b%81]+81*addtab[a/81][b/81];}
int rep(int a){return point[a];}
array<int,2> secant(int a,int b){return {rep(sum(a,b)),rep(sum(a,opposite[b]))};}
int digit(int a,int j){return a/pow3[j]%3;}

void prepare(){
 pow3[0]=1;for(int j=1;j<=9;j++)pow3[j]=3*pow3[j-1];
 for(int i=0;i<243;i++)for(int j=0;j<243;j++)addtab[i][j]=(i%3+j%3)%3+3*addtab[i/3][j/3];
 for(int u=0;u<N;u++){opposite[u]=sum(u,u);point[u]=min(u,opposite[u]);}
 }
int quotient(int a,int v){
 int j=0;while(!digit(a,j))j++;
 int coeff=digit(a,j)*digit(v,j)%3;
 int x=sum(v,coeff==1?opposite[a]:coeff==2?a:0);
 return x%pow3[j]+pow3[j]*(x/pow3[j+1]);
}
using Block=array<int,4>;
struct Shape{
 vector<int> coords;array<Block,6> blocks;
};
vector<int> space(const Block& b,const vector<int>& c){
 vector<int> l{0};
 for(int j=0;j<3;j++){int x=c[b[j]];vector<int> t=l;for(int v:t){l.push_back(sum(v,x));l.push_back(sum(v,opposite[x]));}}
 set<int> p;for(int v:l)if(v)p.insert(rep(v));
 return vector<int>(p.begin(),p.end());
}
// Forbid projection kernels which cause a positive collision, a collinear cap
// triple, overlapping ordinary host points, or incompatible saturated secants.
bool protected_points(const Shape& s,array<bool,N>& forbidden){
 const auto& c=s.coords;
 vector<pair<int,int>> owner;
 for(int x:c){if(x==0)return false;owner.emplace_back(rep(x),-1);}
 for(int i=0;i<(int)c.size();i++)for(int j=0;j<i;j++){
  if(rep(c[i])==rep(c[j]))return false;
  for(int t:secant(c[i],c[j]))for(int k=0;k<(int)c.size();k++)if(k!=i&&k!=j){
   if(t==rep(c[k]))return false;
   for(int v:secant(t,c[k]))forbidden[v]=true;
  }
 }
 bool covered[4][32]{};
 for(int i=0;i<6;i++){
  auto b=s.blocks[i];auto P=space(b,c);if(P.size()!=13)return false;
  set<int> shortset;for(int x:b)shortset.insert(rep(c[x]));
  if(shortset.size()!=4||any_of(shortset.begin(),shortset.end(),[&](int v){return !binary_search(P.begin(),P.end(),v);}))return false;
  for(int h=0;h<4;h++)if(find(b.begin(),b.end(),h)!=b.end())for(int x:b)covered[h][x]=true;
  for(int x:P){forbidden[x]=true;if(!shortset.count(x))owner.emplace_back(x,i);}
 }
 for(int h=0;h<4;h++)for(int k=0;k<(int)c.size();k++)if(h!=k&&!covered[h][k])
  for(int t:secant(c[h],c[k]))owner.emplace_back(t,6+h);
 for(size_t i=0;i<owner.size();i++){
  int a=owner[i].first;
  if(a==0)return false;forbidden[a]=true;
  for(size_t j=0;j<i;j++){
   int b=owner[j].first,tag=owner[j].second;
   if(tag>=6&&tag==owner[i].second)continue;
   if(a==b)return false;
   for(int v:secant(a,b))forbidden[v]=true;
  }
 }
 return true;
}
static map<array<int,6>,array<array<int,3>,3>> factor;
int det(const array<array<int,3>,3>& a){
 int z=0;
 for(int j=0;j<3;j++)z+=a[0][j]*(a[1][(j+1)%3]*a[2][(j+2)%3]-a[1][(j+2)%3]*a[2][(j+1)%3]);
 return (z%3+3)%3;
}
void prepare_factors(){
 for(int key=0;key<19683;key++){
  int v=key;array<array<int,3>,3>B{};
  for(auto&r:B)for(auto&x:r){x=v%3;v/=3;}
  if(!det(B))continue;array<int,6> G{};int p=0;
  for(int i=0;i<3;i++)for(int j=0;j<=i;j++){for(int k=0;k<3;k++)G[p]+=B[i][k]*B[j][k];G[p++]%=3;}
  factor[G]=B;
 }
}
bool recover(const vector<int>& c,int dim,array<int,3>&neg){
 int S[9][9]{};
 for(int v=0;v<12;v++)for(int i=0;i<dim;i++)for(int j=0;j<dim;j++)S[i][j]+=digit(c[v],i)*digit(c[v],j);
 for(int i=0;i<dim;i++)for(int j=0;j<dim;j++)S[i][j]%=3;
 for(int i=0;i<dim;i++)for(int j=i+1;j<dim;j++)for(int k=j+1;k<dim;k++){
  array<int,3> p{i,j,k};array<int,6>G{S[i][i],S[j][i],S[j][j],S[k][i],S[k][j],S[k][k]};
  auto found=factor.find(G);if(found==factor.end())continue;auto B=found->second;
  int R[9][3]{};
  for(int h=0;h<dim;h++)for(int z=0;z<27;z++){
   bool good=true;for(int u=0;u<3;u++)if((z%3*B[u][0]+z/3%3*B[u][1]+z/9*B[u][2])%3!=S[h][p[u]])good=false;
   if(good){R[h][0]=z%3;R[h][1]=z/3%3;R[h][2]=z/9;break;}
  }
  for(int a=0;a<dim;a++)for(int b=0;b<dim;b++)if((R[a][0]*R[b][0]+R[a][1]*R[b][1]+R[a][2]*R[b][2])%3!=S[a][b])return false;
  neg={};for(int u=0;u<3;u++){for(int a=0;a<dim;a++)neg[u]+=pow3[a]*R[a][u];neg[u]=rep(neg[u]);}sort(neg.begin(),neg.end());return true;
 }
 return false;
}
// Kernel quotient classification: the residual quadratic form on a hyperplane
// perpendicular to a (nonradical) vector loses a nonsingular line or a hyperbolic plane.
struct ReducedGram{
 int rank=0,disc=1;
 vector<pair<int,int>> images;
 ReducedGram(const vector<int>& cols,int D){
  int G[9][9]{},B[9][9]{};for(int h=0;h<12;h++){int v=cols[h];for(int i=0;i<D;i++)for(int j=0;j<D;j++)G[i][j]=(G[i][j]+digit(v,i)*digit(v,j))%3;}
  for(int i=0;i<D;i++)B[i][i]=1;
  auto form=[&](int i,int j){int t=0;for(int u=0;u<D;u++)for(int v=0;v<D;v++)t+=B[i][u]*G[u][v]*B[j][v];return t%3;};
  vector<int> ir,ig;
  for(int i=0;i<D;i++){
   int p=i;while(p<D&&!form(p,p))p++;
   if(p==D){for(int j=i;j<D&&p==D;j++)for(int k=j+1;k<D;k++)if(form(j,k)){for(int u=0;u<D;u++)B[j][u]=(B[j][u]+B[k][u])%3;p=j;break;}}
   if(p==D)break;for(int u=0;u<D;u++)swap(B[p][u],B[i][u]);int d=form(i,i);disc=disc*d%3;rank++;
   int img=0;for(int u=0;u<D;u++){int t=0;for(int v=0;v<D;v++)t+=G[u][v]*B[i][v];img+=pow3[u]*(t%3);}
   ir.push_back(img);ig.push_back(d);
   for(int j=i+1;j<D;j++){int t=(2*form(i,j)*d)%3;for(int u=0;u<D;u++)B[j][u]=(B[j][u]+t*B[i][u])%3;}
  }
  if(rank<=9){
   images={{0,0}};for(int i=0;i<rank;i++){size_t n=images.size();for(size_t j=0;j<n;j++){auto [v,t]=images[j];
   images.emplace_back(sum(v,ir[i]),(t+ig[i])%3);images.emplace_back(sum(v,opposite[ir[i]]),(t+ig[i])%3);}}
  }
 }
};

int lift(int a,int v){int j=0;while(!digit(a,j))j++;auto low=pow3[j];return v%low+3*low*(v/low);}
vector<int> projected(const vector<int>& c,int a){vector<int> v;for(int x:c)v.push_back(rep(quotient(a,x)));return v;}
template<typename T>void all_axes(const T& test,int n,vector<int>& out){for(int v=1;v<n;v++)if(rep(v)==v&&test(v))out.push_back(v);}
struct FinalSpace{
 array<int,13> rays;
 FinalSpace(int a,int b,int c){
  vector<int> u{a,b,c};auto p=secant(a,b);u.push_back(p[0]);u.push_back(p[1]);size_t pcount=0;
  for(int x:{a,b,p[0],p[1]}){rays[pcount++]=x;auto s=secant(x,c);rays[pcount++]=s[0];rays[pcount++]=s[1];}
  rays[pcount++]=c;
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 1;prepare();prepare_factors();ifstream in(argv[1]);ofstream stats(argv[2]),out(argv[3]);
 int id,mask,n,f5,f6,f7;
 while(in>>id>>mask>>n>>f5>>f6>>f7){
  Shape base;base.coords.resize(n);for(auto& blk:base.blocks)for(int& x:blk)in>>x;for(int& x:base.coords){in>>x;x=rep(x);}
  array<bool,N> forbidden{};bool good=protected_points(base,forbidden);long long tests=0,valid=0;
  if(good&&f6){
   ReducedGram universal(base.coords,9);vector<int> axes;
   if(universal.rank>=7){for(auto [v,e]:universal.images)if(v==rep(v)&&v&&!e&&!forbidden[v])axes.push_back(v);}
   else{all_axes([&](int v){return !forbidden[v];},N,axes);}
   sort(axes.begin(),axes.end());for(int a:axes){
    auto c8=projected(base.coords,a);ReducedGram u(c8,8);
    if(u.rank>7)continue;
    vector<int> B;
    if(u.rank>=5){for(auto [v,e]:u.images)if(v&&v==rep(v)&&(u.rank>=6?e==0:true))B.push_back(v);}
    else {all_axes([](int){return true;},6561,B);}
    sort(B.begin(),B.end());for(int b0:B){
     int b=lift(a,b0);auto ab=secant(a,b);
     if(forbidden[b]||forbidden[ab[0]]||forbidden[ab[1]])continue;
     auto c7=projected(c8,b0);ReducedGram v(c7,7);
     vector<int> last;
     if(v.rank==3&&v.disc==1){array<bool,2187> img{};for(auto [r,e]:v.images)img[r]=true;all_axes([&](int x){return !img[x];},2187,last);}
     if(v.rank==4||(v.rank==5&&v.disc==2)){for(auto [r,e]:v.images)if(r&&rep(r)==r&&((v.rank==4&&e==v.disc)||(v.rank==5&&!e)))last.push_back(r);}
     for(int c0:last){
      int c=lift(a,lift(b0,c0));FinalSpace W(a,b,c);bool validcore=true;for(int t:W.rays)if(forbidden[t]){validcore=false;break;}if(!validcore)continue;
      // Choose the earliest eligible anchor of this exact projective kernel, then
      // the earliest eligible second axis in the projected kernel. These tests
      // remove duplicates without presupposing that every ray could be first.
      for(int t:W.rays)if(t<a&&binary_search(axes.begin(),axes.end(),t)){validcore=false;break;}
      if(!validcore)continue;
      for(int t:W.rays){int v=rep(quotient(a,t));if(v&&v<b0&&binary_search(B.begin(),B.end(),v)){validcore=false;break;}}
      if(!validcore)continue;
      tests++;Shape S=base;S.coords=projected(c7,c0);array<int,3> neg;if(!recover(S.coords,6,neg))throw runtime_error("tensor prediction failed");
      for(int x:neg){
       auto iter=find(S.coords.begin(),S.coords.end(),x);
       if(iter==S.coords.end())S.coords.push_back(x);else if(iter-S.coords.begin()<12){validcore=false;break;}
      }
      array<bool,N> post{};if(!validcore||!protected_points(S,post))continue;
      valid++;out<<id<<' '<<mask<<" 6 "<<a<<' '<<b<<' '<<c<<' '<<neg[0]<<' '<<neg[1]<<' '<<neg[2];for(int v:S.coords)out<<' '<<v;out<<'\n';
     }
    }
   }
  }
  stats<<id<<' '<<mask<<' '<<good<<' '<<tests<<' '<<valid<<'\n'<<flush;
 }
}
