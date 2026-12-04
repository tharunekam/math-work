#include <cstdint>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using V=std::vector<int>;
struct Mod{
 int p;
 V inv,cb;
 std::vector<bool> iscube;
 std::vector<V> good;
 int m(int v) const{v%=p; return v<0?v+p:v;}
 Mod(int pp):p(pp),inv(p),cb(p),iscube(p),good(p,V(p+1,15)){
  for(int i=0;i<p;++i){cb[i]=m(i*i*i);iscube[cb[i]]=true;for(int j=1;j<p;++j)if(m(i*j)==1)inv[i]=j;}
  for(int l=1;l<p;++l){int u=cb[l],u2=m(u*u),u3=cb[u],D=m(1-u2);
   if(!D)continue;
   for(int t=0;t<=p;t++){
    int a=t==p?0:1,b=t==p?0:t,d=t==p?3:m(3*t*t),n=inv[D],f[9];
    f[1]=m((1-2*u)*a+(1+2*u)*d);f[2]=m(l*((2-u)*a-(2+u)*d));
    f[4]=m(l*(-(1+u)*a-6*b+(1-u)*d));
    f[7]=m(-n*(2*(2*u+u3)*(a-d)+(1+5*u2)*(a+d)));
    f[8]=m(m(l*n)*(2*(1+2*u2)*(a-d)+(5*u+u3)*(a+d)));
    int mask=0;for(int i:{1,2})for(int j:{7,8})if(iscube[m(cb[f[4]]-cb[f[i]]-cb[f[j]])])mask|=1<<((i-1)*2+j-7);
    good[l][t]=mask;
   }
  }
 }
};
struct Poly{V c;int g;int sign;};
void enumer(V &v,std::vector<Poly>& vs,int d,int H){
 if((int)v.size()>d){int g=0,s=0;for(int a:v){g=std::gcd(g,a);if(a)s=a>0?1:-1;}if(s)vs.push_back({v,g,s});return;}
 for(int a=-H;a<=H;a++){v.push_back(a);enumer(v,vs,d,H);v.pop_back();}
}
struct Row{const Mod* md;int l,x;};
int main(int argc,char**argv){
 int degree=std::atoi(argv[1]),H=std::atoi(argv[2]),maxk=std::atoi(argv[3]);
 std::vector<Poly> pol;V v;enumer(v,pol,degree,H);
 std::vector<Mod> mods;for(int p:{31,43,61,67,73,79,97,103,109})mods.emplace_back(p);
 uint64_t tries=0,pass=0;
 for(int k=1;k<=maxk;k++){
  std::vector<Row> rows;
  for(const auto& md:mods)for(int l=1;l<md.p;l++)if(md.m(md.cb[l]*md.cb[l])!=1){
   int z=1; for(int i=0;i<k;i++)z=md.m(z*l);
   rows.push_back({&md,l,z});
  }
  std::vector<V> vals;for(const auto& f:pol){
   V ev;for(auto& row:rows){int v=0;for(auto it=f.c.rbegin();it!=f.c.rend();++it)v=row.md->m(v*row.x+*it);ev.push_back(v);}vals.push_back(ev);
  }
  for(int p=0;p<(int)pol.size();p++)for(int q=0;q<(int)pol.size();q++){
   const auto& a=pol[p];const auto& b=pol[q];
   if(b.sign<0 || std::gcd(a.g,b.g)!=1 || (!a.c.back()&&!b.c.back()))continue;
   int first=0;while(b.c[first]==0)++first;
   bool constf=true;for(int z=0;z<=degree;z++)if(a.c[z]*b.c[first]!=b.c[z]*a.c[first]){constf=false;break;}if(constf)continue;
   ++tries;int mask=15;
   for(int z=0;z<(int)rows.size();z++){
    const auto& row=rows[z];int x=vals[p][z],y=vals[q][z];if(!x&&!y)continue;
    int t=y?(x*row.md->inv[y])%row.md->p:row.md->p;
    mask &=row.md->good[row.l][t];if(!mask)break;
   }
   if(mask){pass++;std::cout<<"section "<<k<<" "<<mask;for(int z:a.c)std::cout<<" "<<z;std::cout<<" /";for(int z:b.c)std::cout<<" "<<z;std::cout<<"\n";}
  }
 }
 std::cerr<<"d "<<degree<<" H "<<H<<" maxk "<<maxk<<" candidates "<<tries<<" passed "<<pass<<"\n";
}
