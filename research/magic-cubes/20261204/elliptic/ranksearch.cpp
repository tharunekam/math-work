#define main variable_main
#include "variable.cpp"
#undef main
#include <string>
#include <fstream>
using namespace std;
struct Rat{string n,d;int mod(Mod const&f)const{int a=0,b=0;for(char c:n)a=(a*10+c-'0')%f.p;for(char c:d)b=(b*10+c-'0')%f.p;return b?f.div(a,b):-1;}};
int main(int ac,char**av){if(ac<2)return 1;ifstream in(av[1]);int D=ac>2?atoi(av[2]):10;vector<pair<int,int>> coeff;for(int a=-D;a<=D;a++)for(int b=-D;b<=D;b++)if(abs(a)+abs(b)>1&&abs(a)+abs(b)<=D)coeff.push_back({a,b});int C=coeff.size();vector<Mod> primes;for(int p=997;p<1700;p+=3){bool prime=true;for(int q=2;q*q<=p;q++)if(p%q==0)prime=false;if(prime)primes.emplace_back(p);}I seeds=0,candidates=0,total=0;vector<I> survived(primes.size());long long k;int n,m;while(in>>k>>n>>m){vector<int>x(n),y(n),t(n);for(int i=0;i<n;i++)in>>x[i]>>y[i]>>t[i];vector<Rat> all(m);for(auto &r:all)in>>r.n>>r.d;vector<int> pole(m,-1);for(int l=0;l<m;l++)for(int i=0;i<n;i++)if(all[l].n==to_string(x[i]/gcd(x[i],t[i]))&&all[l].d==to_string(t[i]/gcd(x[i],t[i])))pole[l]=i;
 for(int i=0;i<n;i++)for(int q=i+1;q<n;q++){seeds++;vector<int>live;for(int l=0;l<m;l++)if(pole[l]!=i&&pole[l]!=q)for(int s=0;s<C;s++)live.push_back(l*C+s);total+=live.size();
 for(size_t j=0;j<primes.size()&&!live.empty();j++){auto&f=primes[j];if(t[i]%f.p==0||t[q]%f.p==0)continue;int a=f.div(x[i],t[i]%f.p),b=f.div(x[q],t[q]%f.p),c=f.div(y[i],t[i]%f.p),d=f.div(y[q],t[q]%f.p),ca=f.cube(a);auto he=f.extensions(a,b,c,d,coeff,D);vector<int>ve(m);for(int l=0;l<m;l++)ve[l]=all[l].mod(f);int pos=0;for(int id:live){int v0=ve[id/C],h0=he[id%C];if(v0<0||h0<0||f.iscube[f.m(h0+f.cube(v0)-ca)])live[pos++]=id;}live.resize(pos);survived[j]+=live.size();}for(int id:live){int l=id/C,s=id%C;auto [u,v]=coeff[s];cout<<k<<' '<<x[i]<<' '<<y[i]<<' '<<t[i]<<' '<<x[q]<<' '<<y[q]<<' '<<t[q]<<' '<<all[l].n<<' '<<all[l].d<<' '<<u<<' '<<v<<'\n';candidates++;}}}
 cerr<<"primes "<<primes.size()<<" coefficients "<<C<<" rectangles "<<seeds<<" cases "<<total<<" modular survivors "<<candidates<<'\n';for(int j=0;j<(int)primes.size();j++)cerr<<primes[j].p<<":"<<survived[j]<<" ";cerr<<'\n';}
