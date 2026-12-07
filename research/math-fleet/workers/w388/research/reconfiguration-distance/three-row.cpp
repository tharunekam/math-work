// Exact three-row search. The separate private-site capacity certificate rules out
// every row below 21221 for any change to the common core.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int H=769551,B=10000,base=1-B,last=H+B,N=last-base+1;
struct Row{int p,a;vector<int> points,priv;};
struct Window{int l,r;vector<int> holes,light;};
int rem(int x,int p){int r=x%p;return r<0?r+p:r;}
int first(int a,int p){return base+rem(a-base,p);}
int countInside(const vector<int>& v,int l,int r){return upper_bound(v.begin(),v.end(),r)-lower_bound(v.begin(),v.end(),l);}
int main(int argc,char** argv){
  assert(argc==4);ifstream in(argv[1]);int p,a;vector<Row> rows;
  while(in>>p>>a)rows.push_back({p,a,{},{}});
  const int L=stoi(argv[2]);assert(L>H && L<=H+2*B);
  vector<int> count(N),tag(N),holes,active;
  for(int i=0;i<rows.size();++i){
    auto& z=rows[i];
    for(int n=first(z.a,z.p);n<=last;n+=z.p){
      z.points.push_back(n);count[n-base]++;tag[n-base]^=i;
    }
  }
  for(int n=base;n<=last;++n){
    if(count[n-base]==0)holes.push_back(n);
    if(count[n-base]==1)rows[tag[n-base]].priv.push_back(n);
  }
  for(int i=0;i<rows.size();++i)
    if(rows[i].p>=21221 && countInside(rows[i].priv,1+B,H-B)<=2)active.push_back(i);
  assert(active.size()==2263);
  vector<Window> windows;map<int,vector<int>> groups;
  for(int l=base;l<=1+B && l+L-1<=last;++l){
    int r=l+L-1;auto s=lower_bound(holes.begin(),holes.end(),l),e=upper_bound(holes.begin(),holes.end(),r);
    if(e-s>6)continue;
    vector<int> h(s,e);assert(!h.empty());
    if(count_if(h.begin(),h.end(),[](int x){return x<1;})>3 || count_if(h.begin(),h.end(),[](int x){return x>H;})>3)continue;
    Window w{l,r,h,{}};
    for(int i:active)if(countInside(rows[i].priv,l,r)<=1)w.light.push_back(i);
    groups[h.front()].push_back(windows.size());windows.push_back(w);
  }
  long long subcases=0,tripleCount=0;int maximumLight=0;
  auto validate=[&](int l,int r,int i,int u,int j,int v,int k,int t){
    vector<int> ans;for(auto &a:rows)ans.push_back(a.a);
    ans[i]=u;ans[j]=v;ans[k]=t;
    vector<char> hit(r-l+1);
    for(int n=0;n<rows.size();n++){
      int q=rows[n].p;for(int x=l+rem(ans[n]-l,q);x<=r;x+=q)hit[x-l]=1;
    }
    assert(find(hit.begin(),hit.end(),0)==hit.end());
    ofstream output(argv[3]);output<<l<<" "<<r<<"\n";
    for(int z=0;z<rows.size();++z)output<<rows[z].p<<" "<<ans[z]<<"\n";
    cout<<"FOUND "<<l<<" "<<r<<" rows "<<rows[i].p<<" "<<rows[j].p<<" "<<rows[k].p<<"\n";
  };
  for(auto& [h,ws]:groups){
    for(int i:active){
      auto& R=rows[i];int u=rem(h,R.p);assert(u!=R.a);
      vector<int> add,drop,possibleNew;
      for(int n=first(u,R.p);n<=last;n+=R.p){
        add.push_back(n);
        if(count[n-base]==1)possibleNew.push_back(tag[n-base]);
      }
      for(int n:R.points){
        if(count[n-base]==1)drop.push_back(n);
        count[n-base]--;tag[n-base]^=i;
      }
      for(int n:add){count[n-base]++;tag[n-base]^=i;}
      for(int wi:ws){
        auto& w=windows[wi];auto l=w.l,r=w.r;
        if(countInside(R.priv,l,r)>2)continue;
        vector<int> uncovered;
        for(int z:w.holes)if(count[z-base]==0)uncovered.push_back(z);
        for(int z:drop)if(l<=z && z<=r)uncovered.push_back(z);
        assert(!uncovered.empty() || countInside(R.priv,l,r)==0);
        int lostLeft=0,lostRight=0;for(int z:uncovered){if(z<1)++lostLeft;if(z>H)++lostRight;}
        if(lostLeft>2 || lostRight>2)continue;
        vector<int> cand=w.light;cand.insert(cand.end(),possibleNew.begin(),possibleNew.end());
        sort(cand.begin(),cand.end());cand.erase(unique(cand.begin(),cand.end()),cand.end());
        vector<pair<int,int>> light;
        for(int j:cand){
          if(j==i || rows[j].p<21221)continue;
          int uniqueSite=base-1,total=0;
          for(int z:rows[j].points)if(l<=z && z<=r && count[z-base]==1){uniqueSite=z;if(++total==2)break;}
          if(total<2)light.emplace_back(j,uniqueSite);
        }
        maximumLight=max(maximumLight,int(light.size()));subcases++;
        for(size_t x=0;x<light.size();++x){
          auto [j,nj]=light[x];auto& J=rows[j];
          // Determine all double-covered sites that are shared with another remaining candidate.
          vector<pair<int,int>> shared;
          for(int z:J.points)if(l<=z && z<=r && count[z-base]==2)shared.emplace_back(tag[z-base]^j,z);
          for(size_t y=x+1;y<light.size();++y){
            auto [k,nk]=light[y];auto& K=rows[k];tripleCount++;
            vector<int> missing=uncovered;
            if(nj>=base)missing.push_back(nj);
            if(nk>=base)missing.push_back(nk);
            for(auto [owner,z]:shared)if(owner==k)missing.push_back(z);
            if(missing.empty()){validate(l,r,i,u,j,J.a,k,K.a);return 0;}
            for(bool reversed:{false,true}){
              int f=reversed?K.p:J.p,g=reversed?J.p:K.p;
              int a0=rem(missing[0],f),b0=-1;bool good=true;
              for(int z:missing)if(rem(z,f)!=a0){
                int v=rem(z,g);
                if(b0<0)b0=v;
                else if(b0!=v){good=false;break;}
              }
              if(good){if(b0<0)b0=0;validate(l,r,i,u,j,reversed?b0:a0,k,reversed?a0:b0);return 0;}
            }
          }
        }
      }
      for(int n:add){count[n-base]--;tag[n-base]^=i;}
      for(int n:R.points){count[n-base]++;tag[n-base]^=i;}
    }
  }
  cout<<"NO "<<L<<" starts "<<windows.size()<<" first_holes "<<groups.size()<<" eligible "<<active.size()<<" "
      <<"first_row_windows "<<subcases<<" candidate_triples "<<tripleCount<<" max_remaining "<<maximumLight<<"\n";
  return 0;
}
