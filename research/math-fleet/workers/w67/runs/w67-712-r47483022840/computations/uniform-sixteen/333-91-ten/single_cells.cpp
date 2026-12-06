#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using Row = array<int, 16>;
using Triple = array<int, 3>;

struct Option {
    int u, qLow, qHigh;
};
int H; int minB;
vector<Row> patterns;
vector<Option> choices[128][11][7];
int qFloor[11][7];
int sizeOf(int mask) { return popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return countr_zero(static_cast<unsigned>(mask)); }

void makePatterns(Row &row, int i, int low, int sum, int squares) {
    if (squares > 29-2*H || sum + (16-i)*low > -5) return;
    if (i == 16) {
        if (sum == -5 && squares == 29-2*H) patterns.push_back(row);
        return;
    }
    for (int u = low; u <= 4; ++u) {
        row[i] = u;
        makePatterns(row, i+1, u, sum+u, squares+u*u);
    }
}

void prepareDegrees() {
    Row row;
    makePatterns(row, 0, -4, 0, 0);
    cerr<<"histograms "<<patterns.size()<<"\n";
    for (auto &byDegree : qFloor) fill(begin(byDegree), end(byDegree), 17);
    for (int p = 0; p < int(patterns.size()); ++p) {
        for (int j = 0; j < 16; ++j) {
            int u = patterns[p][j];
            if (j && u == patterns[p][j-1]) continue;
            vector<int> others(patterns[p].begin(), patterns[p].end());
            others.erase(others.begin()+j);
            for (int b = minB; b <= 6; ++b) {
                int incoming = 9-b-u;
                if (incoming < 0 || incoming > 15) continue;
                int minWeight = 0, maxWeight = 0;
                for (int k = 0; k < incoming; ++k) {
                    minWeight += others[k];
                    maxWeight += others[14-k];
                }
                for (int h = 0; h <= H-2; ++h) {
                    int base = 5*b-17-h-u*(u+1)/2;
                    int qLow = max({0, base-maxWeight, 5*b-29+H-h});
                    int qHigh = min(4-u, base-minWeight);
                    if (qLow > qHigh) continue;
                    choices[p][h][b].push_back({u,qLow,qHigh});
                    qFloor[h][b] = min(qFloor[h][b],qLow);
                }
            }
        }
    }
}


struct Atom{int h,b,u,g,w;};
struct Outside{
    int h,p;
    map<Triple,vector<vector<unsigned long long>>> cache;
    vector<vector<unsigned long long>> const& possibilities(Triple used){
        sort(used.begin(),used.end());if(auto z=cache.find(used);z!=cache.end())return z->second;
        vector<int> us(patterns[p].begin(),patterns[p].end());
        for(int t:used){auto k=find(us.begin(),us.end(),t);if(k==us.end())return cache[used];us.erase(k);}
        vector<vector<unsigned long long>> dp(59,vector<unsigned long long>(8));dp[0][0]=1;
        for(int u:us){
          vector<array<int,3>> opt;for(int hi=0;hi<=h-2;hi++)for(int b=2;b<=6;b++)
          for(auto o:choices[p][hi][b])if(o.u==u)for(int g=o.qLow;g<=o.qHigh;g++)opt.push_back({b,g,hi});
          vector<vector<unsigned long long>> nd(59,vector<unsigned long long>(8));
          for(int b=0;b<=58;b++)for(int g=0;g<=7;g++)if(dp[b][g])for(auto z:opt)if(g+z[1]<=7&&b+z[0]<=58)
            nd[b+z[0]][g+z[1]]|=dp[b][g]<<z[2];
          dp.swap(nd);
        }
        return cache[used]=move(dp);
    }
};
map<array<int,7>,bool> wcache;
bool weights(int p,Triple used,int m,int n,int w){
 sort(used.begin(),used.end());array<int,7> key{p,used[0],used[1],used[2],m,n,w};
 if(auto it=wcache.find(key);it!=wcache.end())return it->second;
 vector<int> u(patterns[p].begin(),patterns[p].end());
 for(int v:used){auto it=find(u.begin(),u.end(),v);if(it==u.end())return wcache[key]=false;u.erase(it);}
 int excess=n-2*(13-m);if(excess<0||n>39)return wcache[key]=false;
 auto opt=[&](bool high){vector<int> base(13,2),c;for(int i=0;i<m;i++)base[high?i:12-i]=0;int val=0;
 for(int i=0;i<13;i++){val+=u[i]*base[i];for(int s=base[i];s<3;s++)c.push_back(u[i]);}
 sort(c.begin(),c.end());for(int i=0;i<excess;i++)val+=c[high?int(c.size())-1-i:i];return val;};
 return wcache[key]=(opt(false)<=w&&w<=opt(true));
}
int main(int argc,char**argv){
 H=stoi(argv[1]);minB=2;prepareDegrees();long long per=0;int print=0;
 for(int p=0;p<int(patterns.size());p++){
  vector<Atom> a;
  for(int hi=0;hi<=H-2;hi++)for(int b=2;b<=6;b++)for(auto o:choices[p][hi][b])
    for(int g=o.qLow;g<=o.qHigh;g++)a.push_back({hi,b,o.u,g,5*b-17-hi-o.u*(o.u+1)/2-g});
  Outside outside{H,p,{}};
  for(int i=0;i<int(a.size());i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
    auto A=a[i],B=a[j],C=a[k];int bs=A.b+B.b+C.b,hs=A.h+B.h+C.h,gs=A.g+B.g+C.g,us=A.u+B.u+C.u,w=A.w+B.w+C.w;
    if(gs>7||hs>2*H)continue;
    int maxHit=bs+H-20;
    if(max({A.h,B.h,C.h,(hs+1)/2})>maxHit)continue;
    for(int hit=max({A.h,B.h,C.h,(hs+1)/2});hit<=min(maxHit,H);hit++){
      int doubles=hs-hit;if(doubles<0||doubles>hs-max({A.h,B.h,C.h}))continue;
      for(int m=(doubles+2)/3;m<=doubles;m++){
        int n=27-bs-us;
        int extra=n-2*(13-m); if(extra<0)continue;
        int third=min(13-m,extra);
        int loose=extra-third;
        int maxCommon=(13-m)+2*third+3*(loose/3)+(loose%3)*(loose%3-1)/2;
        if(maxCommon+doubles<max({18-2*gs,17-gs,10*gs-39}))continue;
        if(!weights(p,{A.u,B.u,C.u},m,27-bs-us,w))continue;
        auto &dp=outside.possibilities({A.u,B.u,C.u});
        if(dp.empty()||!(dp[58-bs][7-gs]&(1ull<<(3*H-hs))))continue;
        per++;cout<<p<<" "<<hit<<" "<<m;for(auto t:{A,B,C}) cout<<" "<<t.b<<" "<<t.h<<" "<<t.u<<" "<<t.g;cout<<'\n';
      }
    }done:;
  }
 }
 cerr<<"H "<<H<<" single maximum matching patterns "<<per<<std::endl;
}
