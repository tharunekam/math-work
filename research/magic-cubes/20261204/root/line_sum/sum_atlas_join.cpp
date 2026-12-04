#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#include <set>
#include <string>
using namespace std;using W=__uint128_t;using I=uint64_t;
W cube(I x){return W(x)*x*x;}
I root(W x,I b){I l=0;while(l<b){I m=l+(b-l+1)/2;if(cube(m)<=x)l=m;else b=m-1;}return l;}
struct Pair{int x,y,s;};struct Edge{int n,s;I lo,hi;};
int main(int argc,char**argv){
 if(argc!=3)return 2;int B=atoi(argv[2]);if(B<3||B>60000)return 2;
 ifstream in(argv[1]);if(!in)return 3;map<I,vector<Pair>> groups;I d;int x,y,s;
 while(in>>d>>x>>y>>s){if(cube(x)+cube(y)!=cube(s)*d||x<=0||x>=y||gcd(x,y)!=1)return 3;groups[d].push_back({x,y,s});}
 if(groups.empty())return 3;
 vector<vector<Edge>> adj(B+1);I arcs=0;
 for(auto& [d,ps]:groups)for(auto& p:ps)for(auto& q:ps)if(p.x!=q.x||p.y!=q.y){
  for(int k=1;k*p.y<=B;k++){int v=k*p.s,g=gcd(v,q.s);Edge e{0,q.s/g,I(v/g)*q.x,I(v/g)*q.y};
   e.n=k*p.x;adj[k*p.y].push_back(e);e.n=k*p.y;adj[k*p.x].push_back(e);arcs+=2;}
 }
 vector<int> pr{7,9,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151};
 vector<vector<char>> cc;for(int p:pr){vector<char>c(p);for(int j=0;j<p;j++)c[j*j%p*j%p]=1;cc.push_back(c);}
 set<array<I,8>> near;I near_raw=0,boyer_raw=0;
 I plans=0,pos=0,mod=0,both=0,full=0,controls=0;array<I,10> hist{};array<array<I,9>,10> rep{};array<I,17> counts{};
 for(int b=1;b<=B;b++){
  auto& v=adj[b];for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++){
   const auto& E=v[i];const auto& F=v[j];int a=E.n,c=F.n;if(a==c||gcd(gcd(a,b),c)!=1)continue;
   I L=lcm(E.s,F.s),bb=b*L,aa=a*L,cc0=c*L;
   if(L>27000000ULL)return 4;W tot=cube(aa)+cube(bb)+cube(cc0);
   // E is an alternative pair at the column through c, F through a.
   I el=E.lo*(L/E.s),eh=E.hi*(L/E.s),fl=F.lo*(L/F.s),fh=F.hi*(L/F.s);
   for(int dir=0;dir<2;dir++){plans++;I f=dir?fh:fl,g=dir?fl:fh;W ss=cube(el)+cube(f),tt=cube(eh)+cube(g);if(ss>=tot||tt>=tot)continue;pos++;
    W u=tot-ss,vv=tot-tt;bool uok=true,vok=true;
    for(size_t h=0;h<pr.size();h++){if(uok)uok=cc[h][u%pr[h]];if(vok)vok=cc[h][vv%pr[h]];if(uok&&vok)counts[h]++;if(!uok&&!vok)break;}
    if(!uok&&!vok)continue;if(uok&&vok)mod++;
    I ur=uok?root(u,2ULL*B*L):0,vr=vok?root(vv,2ULL*B*L):0;
    uok=uok&&cube(ur)==u;vok=vok&&cube(vr)==vv;
    if(uok!=vok){
     array<I,8> key{aa,bb,cc0,f,g,el,eh,uok?ur:vr};sort(key.begin(),key.end());
     if(adjacent_find(key.begin(),key.end())==key.end()){
      I common=0;for(I n:key)common=gcd(common,n);for(I& n:key)n/=common;
      array<I,8> boyer{51,72,115,162,165,178,618,619};if(key==boyer)boyer_raw++;
      near_raw++;if(near.insert(key).second){
       array<I,9> grid{aa,bb,cc0,f,ur,el,g,vr,eh};cout<<"eight";for(int h=0;h<9;h++){if((!uok&&h==4)||(!vok&&h==7))cout<<" ?";else cout<<' '<<grid[h]/common;}cout<<'\n';
      }
     }
    }
    if(!uok||!vok)continue;both++;
    array<I,9> all{aa,bb,cc0,f,ur,el,g,vr,eh},ordered=all;sort(ordered.begin(),ordered.end());
    int nd=unique(ordered.begin(),ordered.end())-ordered.begin();if(!hist[nd]++)rep[nd]=all;
    if(nd!=9)continue;
    full++;cout<<"witness";for(I t:all)cout<<' '<<t;cout<<'\n';
   }
   if((plans%16382)==0){W r=tot-cube(aa)-cube(bb),t=tot-cube(bb)-cube(cc0);
    for(size_t h=0;h<pr.size();h++)if(!cc[h][r%pr[h]]||!cc[h][t%pr[h]])return 5;
    if(root(r,2ULL*B*L)!=cc0||root(t,2ULL*B*L)!=aa)return 6;controls++;}
  }
 }
 cout<<"row_cap "<<B<<" arcs "<<arcs<<" orientations "<<plans<<" both_positive "<<pos<<" after_mod "<<mod<<" both_exact "<<both<<" full "<<full<<" Latin_controls "<<controls<<" eight_orientations "<<near_raw<<" eight_root_sets "<<near.size()<<" Boyer_orientations "<<boyer_raw<<"\n";
 for(int k=1;k<=9;k++)if(hist[k]){cout<<"distinct "<<k<<" count "<<hist[k]<<" example";for(I a:rep[k])cout<<' '<<a;cout<<'\n';}
 for(size_t k=0;k<pr.size();k++)cout<<"stage "<<pr[k]<<' '<<counts[k]<<"\n";
}
