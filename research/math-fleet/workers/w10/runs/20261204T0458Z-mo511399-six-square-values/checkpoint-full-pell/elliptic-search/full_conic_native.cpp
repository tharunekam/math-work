#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

using Poly = std::vector<int>;
int prime;
int mod(long long v){v%=prime;return int(v<0?v+prime:v);}
int power(int a,int n){int r=1;while(n){if(n&1)r=mod(r*a);a=mod(a*a);n/=2;}return r;}
int inv(int a){assert(a);return power(a,prime-2);}
void trim(Poly& a){while(!a.empty()&&!a.back())a.pop_back();}
Poly add(Poly a,const Poly& b,int s=1){a.resize(std::max(a.size(),b.size()));for(size_t i=0;i<b.size();++i)a[i]=mod(a[i]+s*b[i]);trim(a);return a;}
Poly scale(Poly a,int s){for(int& x:a)x=mod(x*s);trim(a);return a;}
Poly mul(const Poly& a,const Poly& b){if(a.empty()||b.empty())return {};Poly c(a.size()+b.size()-1);for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)c[i+j]+=a[i]*b[j];for(int& x:c)x=mod(x);trim(c);return c;}
std::pair<Poly,Poly> divmod(Poly a,const Poly& b){assert(!b.empty());Poly q(a.size()>=b.size()?a.size()-b.size()+1:0);int t=inv(b.back());while(a.size()>=b.size()){int j=int(a.size()-b.size()),c=mod(a.back()*t);q[j]=c;for(size_t i=0;i<b.size();++i)a[i+j]=mod(a[i+j]-c*b[i]);trim(a);}trim(q);return {q,a};}
Poly rem(Poly a,const Poly& b){return divmod(std::move(a),b).second;}
Poly ppow(Poly a,int n){Poly r{1};while(n){if(n&1)r=mul(r,a);n/=2;if(n)a=mul(a,a);}return r;}
Poly reciprocal(Poly a,Poly m){Poly b=m,x{1},y{};while(!b.empty()){auto qr=divmod(a,b);a=b;b=qr.second;Poly next=add(x,mul(qr.first,y),-1);x=y;y=next;}assert(a.size()==1);return rem(scale(x,inv(a[0])),m);}
int coeff(const Poly& a,int i){return i>=0&&i<int(a.size())?a[i]:0;}
Poly M;
std::map<Poly,Poly> roots;
Poly rootlift(const Poly& num,const Poly& den,int order){
 Poly c=rem(mul(num,reciprocal(den,M)),M);auto it=roots.find(c);if(it==roots.end())return {};Poly a=it->second;assert(!a.empty());
 int n=1;while(n<order){n=std::min(2*n,order);auto m=ppow(M,n);auto target=rem(mul(num,reciprocal(den,m)),m);a=rem(scale(add(a,rem(mul(target,reciprocal(a,m)),m)),inv(2)),m);}return a;
}
std::vector<int> pivots(std::vector<Poly> rows,int cols){std::map<int,Poly> base;std::vector<int> ids;for(size_t i=0;i<rows.size();++i){Poly a=rows[i];for(auto& [j,b]:base){int x=a[j];if(x)for(int l=0;l<cols;++l)a[l]=mod(a[l]-x*b[l]);}int j=0;while(j<cols&&!a[j])++j;if(j==cols)continue;int f=inv(a[j]);for(auto& x:a)x=mod(x*f);base[j]=a;ids.push_back(int(i));if(int(ids.size())==cols)break;}return ids;}
Poly readpoly(std::istream& in){int n;in>>n;Poly x(n);for(int& t:x)in>>t;trim(x);return x;}
int main(int argc,char** argv){assert(argc==4);std::ifstream in(argv[1]);int first=std::atoi(argv[2]),last=std::atoi(argv[3]),ns,nf;in>>prime>>ns;auto D=readpoly(in),Nv=readpoly(in),Nc=readpoly(in);M=scale(D,inv(D.back()));assert(M.size()==3);
 for(int a=0;a<prime;++a)for(int b=0;b<prime;++b){Poly f{a,b};trim(f);roots[rem(mul(f,f),M)]=f;}
 in>>nf;std::vector<Poly> factors;for(int i=0;i<nf;++i)factors.push_back(readpoly(in));int nl;in>>nl;
 for(int ix=0;ix<nl;++ix){std::vector<Poly> labs;for(int i=0;i<3;++i){int m;in>>m;Poly f{1};for(int j=0;j<nf;++j)if(m>>j&1)f=mul(f,factors[j]);labs.push_back(f);}
 const Poly &A=labs[0],&B=labs[1],&C=labs[2];
 for(int s:{1,ns})for(int t:{1,ns}){Poly S1=rootlift(mul(Nv,A),scale(B,s),2*last),S2=rootlift(mul(Nc,A),scale(C,t),2*last);
 for(int d=first;d<=last;d+=2){int l=d-int(A.size()-1)/2,j=d+1-int(B.size()-1)/2,h=d+2-int(C.size()-1)/2;if(std::min({l,j,h})<0)continue;
 std::cout<<d<<' '<<ix<<' '<<s<<' '<<t<<' '<<l+1;
 if(S1.empty()||S2.empty()){std::cout<<" -1\n";continue;}
 auto m=ppow(M,d),m2=mul(m,m),ss1=rem(S1,m2),ss2=rem(S2,m2);
 Poly U=rem(mul(scale(mul(B,ss1),s),reciprocal(add(Nv,D,-1),m2)),m2),V=rem(mul(scale(mul(C,ss2),t),reciprocal(add(Nc,mul(D,D),-1),m2)),m2);
 int sz=(2*d-1-j)+(2*d-1-h)+2*d;std::vector<Poly> mat(sz,Poly(l+1));
 for(int i=0;i<=l;++i){Poly F(i+1);F.back()=1;auto H1=rem(mul(ss1,F),m2),H2=rem(mul(ss2,F),m2),g=rem(H1,m),hh=rem(H2,m);
 auto W=rem(add(mul(U,add(H1,g,-1)),mul(V,add(H2,hh,-1)),-1),m2);auto qr=divmod(W,m);assert(qr.second.empty());
 int row=0;for(int n=j+1;n<2*d;++n)mat[row++][i]=coeff(g,n);for(int n=h+1;n<2*d;++n)mat[row++][i]=coeff(hh,n);for(int n=0;n<2*d;++n)mat[row++][i]=coeff(qr.first,n);assert(row==sz);}
 auto ids=pivots(mat,l+1);std::cout<<' '<<ids.size();for(auto i:ids)std::cout<<' '<<i;std::cout<<'\n';}
 }}
}
