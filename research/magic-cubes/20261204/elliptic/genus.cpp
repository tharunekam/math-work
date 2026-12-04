#include <iostream>
#include <algorithm>
#include <vector>
#include <stdexcept>
#include <map>
#include <array>
#include <cstdlib>
using namespace std;
int p=1009;vector<int> iv;
int mod(long long z){z%=p;return z<0?z+p:z;}
struct Poly: vector<int>{using vector<int>::vector;};
void clean(Poly &x){while(!x.empty()&&x.back()==0)x.pop_back();}
Poly cc(int c){return mod(c)?Poly{mod(c)}:Poly{};}
Poly operator+(Poly a,Poly const&b){if(a.size()<b.size())a.resize(b.size());for(size_t i=0;i<b.size();i++)a[i]=mod(a[i]+b[i]);clean(a);return a;}
Poly operator-(Poly a,Poly const&b){if(a.size()<b.size())a.resize(b.size());for(size_t i=0;i<b.size();i++)a[i]=mod(a[i]-b[i]);clean(a);return a;}
Poly scl(Poly a,int k){for(auto &x:a)x=mod(x*k);clean(a);return a;}
Poly operator*(Poly const&a,Poly const&b){if(a.empty()||b.empty())return {};Poly c(a.size()+b.size()-1);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return c;}
Poly operator/(Poly a,Poly const&b){if(b.empty())throw runtime_error("div0");if(a.size()<b.size())return {};Poly q(a.size()-b.size()+1);int il=iv[b.back()];while(a.size()>=b.size()){int n=a.size()-b.size(),v=a.back()*il%p;q[n]=v;for(size_t j=0;j<b.size();j++)a[n+j]=mod(a[n+j]-v*b[j]);clean(a);}return q;}
Poly operator%(Poly a,Poly const&b){if(b.empty())throw runtime_error("mod0");int il=iv[b.back()];while(a.size()>=b.size()){int n=a.size()-b.size(),v=a.back()*il%p;for(size_t j=0;j<b.size();j++)a[n+j]=mod(a[n+j]-v*b[j]);clean(a);}return a;}
Poly gcd0(Poly a,Poly b){while(!b.empty()){Poly c=a%b;a=b;b=c;}return a.empty()?a:scl(a,iv[a.back()]);}
Poly deriv(Poly a){if(a.size()<2)return {};for(size_t i=1;i<a.size();i++)a[i-1]=a[i]*i%p;a.pop_back();return a;}
struct F{Poly n,d;F(int n=0):n(cc(n)),d(cc(1)){} F(Poly n):n(n),d(cc(1)){} F(Poly n_,Poly d_){if(d_.empty())throw runtime_error("pole");auto g=gcd0(n_,d_);n=n_/g;d=d_/g;int k=iv[d.back()];d=scl(d,k);n=scl(n,k);}};
F operator+(F const&a,F const&b){return {a.n*b.d+a.d*b.n,a.d*b.d};}F operator-(F const&a,F const&b){return {a.n*b.d-a.d*b.n,a.d*b.d};}F operator*(F const&a,F const&b){return {a.n*b.n,a.d*b.d};}F operator/(F const&a,F const&b){return {a.n*b.d,a.d*b.n};}
F cube(F const&x){return F(x.n*x.n*x.n,x.d*x.d*x.d);}
vector<F> moves(F a,F b,F c,F d){vector<F>v;for(int i=0;i<2;i++){F u=i?c:a,w=i?d:b,uu=cube(u),ww=cube(w);v.push_back(w*(2*uu-ww)/(uu+ww));v.push_back((0-u)*(2*ww-uu)/(uu+ww));}
 for(int i=0;i<2;i++){F x=i?0-d:c,y=i?0-c:d,s=(y-b)/(x-a),t=b-s*a;F r=(0-3*s*s*t)/(cube(s)-1)-a-x;v.push_back(r);v.push_back(0-(s*r+t));}return v;}
int br(Poly const&n){if(n.size()<2)return 0;Poly g=gcd0(n,deriv(n)),w=n/g;int cnt=0,i=1;while(w.size()>1){Poly y=gcd0(w,g);if(i%3)cnt+=(int)w.size()-(int)y.size();w=y;g=g/y;i++;}if(g.size()>1)throw runtime_error("unexpected p-th power");return cnt;}
int main(int ac,char**av){int mode=ac>1?atoi(av[1]):0,start=ac>2?atoi(av[2]):2,stop=ac>3?atoi(av[3]):10;p=ac>4?atoi(av[4]):1009;iv.resize(p);iv[1]=1;for(int i=2;i<p;i++)iv[i]=p-(p/i)*iv[p%i]%p;map<int,int> hist;for(int i=start;i<=stop;i++){F h=mode?F(i):F(Poly{0,1}),k=mode?F(Poly{0,1}):F(i),k3=cube(k),v=k3*k3-1;F a=k*(3*h*h-6*h+v),c=k*(3*h*h+6*h+v),b=3*h*h-6*k3*h-v,d=3*h*h+6*k3*h-v;try{auto E=moves(a,c,b,d),G=moves(a,b,c,d);int mg=10000;vector<pair<int,int>>minp;for(int j=0;j<8;j++)for(int w=0;w<8;w++){F z=cube(E[j])+cube(G[w])-cube(a);int n=br(z.n)+br(z.d)+((int(z.n.size())-int(z.d.size()))%3!=0);if(z.n.empty())n=-98;hist[n-2]++;if(n<mg){mg=n;minp.clear();}if(n==mg)minp.push_back({j,w});if(i==start&&stop==start)cerr<<j<<','<<w<<':'<<n-2<<' ';}cout<<i<<' '<<mg-2;for(auto [j,w]:minp)cout<<' '<<j<<','<<w;cout<<'\n';}catch(exception const&e){cout<<i<<" exceptional "<<e.what()<<'\n';}}for(auto [g,v]:hist)cerr<<g<<":"<<v<<" ";cerr<<'\n';}
