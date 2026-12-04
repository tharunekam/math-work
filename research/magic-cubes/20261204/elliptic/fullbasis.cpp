#define main ignored_main
#include "variable.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <string>
using namespace std;
struct Qstring{string val;int res(Mod const&f)const{int num=0,den=1,sg=1;bool d=false;for(char c:val){if(c=='-'){sg=-sg;continue;}if(c=='/'){d=true;den=0;continue;}if(d)den=(10*den+c-'0')%f.p;else num=(10*num+c-'0')%f.p;}return den?f.div(sg*num,den):-1;}};
int main(int ac,char**av){if(ac<2)return 1;ifstream in(av[1]);int R3=ac>2?atoi(av[2]):30,R4=ac>3?atoi(av[3]):14;vector<Mod>ps;for(int p=997;ps.size()<44;p+=3){bool ok=true;for(int j=2;j*j<=p;j++)if(p%j==0)ok=false;if(ok)ps.emplace_back(p);}Qstring zz,a3,b0,scale,shift;int rk;while(in>>zz.val>>a3.val>>b0.val>>scale.val>>shift.val>>rk){vector<Qstring> ep(2*rk);for(auto&r:ep)in>>r.val;int D=rk>=4?R4:R3,base=2*D+1;vector<I> live;I tested=0;bool initial=true;for(auto&f:ps){int z=zz.res(f),a=a3.res(f),beta=b0.res(f),k=scale.res(f),r=shift.res(f);if(min({z,a,beta,k,r})<0||!k)continue;int mB=f.m(beta+f.div(a*a,4));if(!mB)continue;vector<Pt> gens;for(int i=0;i<rk;i++){int X=ep[2*i].res(f),Y=ep[2*i+1].res(f);if(X<0||Y<0)break;Y=f.m(Y+f.div(a,2));if(f.m(Y*Y-f.cube(X)-mB))abort();gens.push_back({X,Y});}if((int)gens.size()!=rk)continue;int z2=f.m(z*z),z3=f.cube(z);int A=f.m(-17*z3+3*z2-3*z+1),B=f.m(-129*z3-9*z2-27*z-3),C=f.m(-69*z3+9*z2+9*z+3),F=f.m(-z3-3*z2+21*z-1);if(!A)continue;int ha=f.m(B*B-3*A*C),hb=f.m(B*C-9*A*F),hc=f.m(C*C-3*B*F);vector<int> square(f.p),allow(f.p);vector<vector<int>> roots(f.p);for(int v=0;v<f.p;v++){square[f.m(v*v)]=1;roots[f.cube(v)].push_back(v);}for(int u=0;u<f.p;u++){if(!f.iscube[u]||!square[f.div(I(3*z2+1)*u-1,3)])continue;int Fu=f.m(I(f.m(I(f.m(I(A)*u+B))*u+C))*u+F),hu=f.m(I(f.m(I(ha)*u+hb))*u+hc);for(int w:roots[Fu])if(w){int X=f.div(4*hu,f.m(w*w));allow[f.div(X-r,f.m(k*k))]=1;}}
 // Cubes with p-adic denominators may reduce to [1:w:0] on the source.
 // Here w^3=A and the covariant generally has finite X=4*ha/w^2.
 for(int w:roots[A])if(w){int X=f.div(4*ha,f.m(w*w));allow[f.div(X-r,f.m(k*k))]=1;}
 vector<vector<Pt>> ms(rk,vector<Pt>(base));for(int j=0;j<rk;j++)for(int n=1;n<=D;n++){auto h=f.plus(ms[j][D+n-1],gens[j]);ms[j][D+n]=h;ms[j][D-n]=f.neg(h);}if(initial){auto visit=[&](auto&&self,int j,I id,Pt pt,bool started)->void{if(j==rk){if(!started)return;tested++;if(pt.x<0||allow[pt.x])live.push_back(id);return;}for(int n=started?-D:0;n<=D;n++)self(self,j+1,id*base+n+D,f.plus(pt,ms[j][n+D]),started||n);};visit(visit,0,0,{},false);initial=false;}else{size_t next=0;for(I id:live){I n=id;Pt pt;for(int j=rk-1;j>=0;j--){pt=f.plus(pt,ms[j][n%base]);n/=base;}if(pt.x<0||allow[pt.x])live[next++]=id;}live.resize(next);}if(live.empty())break;}
 cerr<<zz.val<<" rank "<<rk<<" radius "<<D<<" up-to-sign "<<tested<<" surviving "<<live.size()<<'\n';for(I id:live){vector<int>vv(rk);for(int j=rk-1;j>=0;j--){vv[j]=id%base-D;id/=base;}cout<<zz.val;for(int n:vv)cout<<' '<<n;cout<<'\n';}}
}
