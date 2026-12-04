#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Vec=array<int,4>;
struct Link {int a,b,d;};
struct Descriptor {int node,l=-1,r=-1;vector<int> u,v;};
struct Value {int id,l,r;Vec u,v;};
struct Bounds {int l,h;};
struct Geometry {
  vector<int> J;int k;array<Bounds,78> initial;array<int,13> caps,b;
  vector<Descriptor>A,F,G;vector<Link> base;
};
vector<int> readvec(){int n;cin>>n;vector<int>v(n);for(auto &i:v)cin>>i;return v;}
bool le(Vec a,Vec b){for(int i=0;i<4;i++)if(a[i]>b[i])return false;return true;}
int idx(int i,int t){return 6*(i%13)+t-1;}
void read(Geometry &g,int n) {
  g.J.resize(n);for(auto &v:g.J)cin>>v;cin>>g.k;
  for(auto &v:g.initial)cin>>v.l>>v.h;
  for(auto &v:g.caps)cin>>v;
  for(int type=0;type<3;type++){
    int m;cin>>m;
    for(int j=0;j<m;j++){
      Descriptor d;cin>>d.node;
      if(type==1)cin>>d.l>>d.r;
      d.u=readvec();if(type==2)d.v=readvec();
      (type==0?g.A:type==1?g.F:g.G).push_back(d);
    }
  }
  for(int i=0;i<13;i++)for(int t=2;t<=6;t++){
    for(auto u:{idx(i,t-1),idx(i+1,t-1)}){
      int v=idx(i,t);
      if(g.initial[u].l==8 && g.initial[v].l==8)continue;
      g.base.push_back({u,v,1});
    }
  }
}
void solve(Geometry &g) {
  auto b=g.b;auto B=g.initial;auto links=g.base;
  auto angular=[&](const vector<int>&s){
    Vec v={};for(int j:s){assert(b[j]>0);for(int k=0;k<b[j];k++)v[k]++;}
    return v;
  };
  auto can=[&](int i,int j,int d){
    if(B[i].l+d>B[j].h)return false;
    links.push_back({i,j,d});return true;
  };
  for(int j=0;j<13;j++)if(b[j])B[idx(j,1)]={b[j],b[j]};
  for(int type=0;type<3;type++){
    vector<Value> vals;
    for(auto& desc:(type==0?g.A:type==1?g.F:g.G)){
      int l=0,r=0;
      if(type==1){l=b[desc.l];r=b[desc.r];if(l>r)swap(l,r);}
      vals.push_back({desc.node,l,r,angular(desc.u),angular(desc.v)});
    }
    auto below=[&](const Value &a,const Value &b){
      if(type==0)return le(a.u,b.u);
      if(type==1)return a.l<=b.l&&a.r<=b.r&&le(b.u,a.u);
      return (le(b.u,a.u)&&le(b.v,a.v))||(le(b.v,a.u)&&le(b.u,a.v));
    };
    for(unsigned i=0;i<vals.size();i++)for(unsigned j=0;j<i;j++){
      auto&a=vals[i];auto&bb=vals[j];bool ab=below(a,bb),ba=below(bb,a);
      if(ab && !can(a.id,bb.id,!ba))return;
      if(ba && !can(bb.id,a.id,!ab))return;
    }
  }
  bool changed=true;
  while(changed){
    changed=false;
    for(auto e:links){
      int a=B[e.a].l+e.d;if(a>B[e.b].h)return;
      if(a>B[e.b].l){B[e.b].l=a;changed=true;}
      a=B[e.b].h-e.d;if(a<B[e.a].l)return;
      if(a<B[e.a].h){B[e.a].h=a;changed=true;}
    }
  }
  // The H chords span six-step diameter-free intervals. Equal six sides and
  // equal five two-step ranks (or identical F descriptors) force a regular arc.
  for(int j:g.J){
    int s=(j+6)%13;auto l=B[idx(s,1)];
    if(l.l!=l.h)continue;bool identical=true;
    for(int p=1;p<6;p++){auto u=B[idx(s+p,1)];identical&=u.l==l.l&&u.h==l.h;}
    if(!identical)continue;
    auto h=B[idx(s,2)];bool ranks=h.l==h.h;
    for(int p=1;p<5;p++){auto u=B[idx(s+p,2)];ranks&=u.l==h.l&&u.h==h.h;}
    if(ranks)return;
    Vec middle={};bool formulas=true;
    for(int p=0;p<5;p++){
      auto it=find_if(g.F.begin(),g.F.end(),[&](auto &d){return d.node==idx(s+p,2);});
      if(it==g.F.end()){formulas=false;break;}
      Vec u=angular(it->u);if(p==0)middle=u;else if(u!=middle)formulas=false;
    }
    if(formulas)return;
  }
  cout<<"word ";for(auto v:b)cout<<v;
  cout<<" ranks ";for(auto h:B)cout<<h.l<<h.h;cout<<'\n';
}
void words(Geometry&g,int i){
 if(i==13){solve(g);return;}
 if(!g.caps[i]){g.b[i]=0;words(g,i+1);return;}
 for(int v=1;v<=g.caps[i];v++){g.b[i]=v;words(g,i+1);}
}
int main(){int n;while(cin>>n){Geometry g;read(g,n);cout<<"shape ";for(auto x:g.J)cout<<x<<',';cout<<" removed "<<g.k<<'\n';words(g,0);} }
