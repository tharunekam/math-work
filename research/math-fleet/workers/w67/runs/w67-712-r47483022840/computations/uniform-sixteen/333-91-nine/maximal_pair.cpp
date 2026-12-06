#include "local.hpp"
struct T {int p,b,h,g;Triple us;int hmax,m,w;};
using Caps=array<int,10>;
struct External {
    using State=array<array<array<signed char,101>,31>,11>;
    map<vector<int>,State> cache;
    map<array<int,12>,Caps> crossCache;
    int p;
    const State &get(vector<int> used) {
        sort(used.begin(),used.end());
        if(auto it=cache.find(used);it!=cache.end())return it->second;
        vector<int> other(patterns[p].begin(),patterns[p].end());
        for(int u:used)other.erase(find(other.begin(),other.end(),u));
        State dp; auto reset=[](State& s){for(auto &a:s)for(auto &b:a)b.fill(-90);};reset(dp);
        dp[0][0][50]=0;
        int num=0;
        for(int u:other){
            State next;reset(next);
            for(int m=0;m<=num;m++)for(int n=0;n<=3*num;n++)for(int w=0;w<=100;w++)if(dp[m][n][w]>=0){
                for(int r=0;r<=3;r++){
                    if(w+r*u<0||w+r*u>100)abort();auto &v=next[m+(r<2)][n+r][w+r*u];
                    v=max<int>(v,dp[m][n][w]+r*(r-1)/2);
                }
            }
            dp=next;num++;
        }
        for(int m=1;m<=10;m++)for(int n=0;n<=30;n++)for(int w=0;w<=100;w++)dp[m][n][w]=max(dp[m][n][w],dp[m-1][n][w]);
        return cache[used]=dp;
    }
    const Caps& possible(const T& a,const T& b,int d,int x){
        int n=27-a.b-a.us[0]-a.us[1]-a.us[2];
        array<int,12> key{a.us[0],a.us[1],a.us[2],b.us[0],b.us[1],b.us[2],n,a.w,d,x,a.g,0};
        if(auto it=crossCache.find(key);it!=crossCache.end())return it->second;
        vector<int> used(a.us.begin(),a.us.end());used.insert(used.end(),b.us.begin(),b.us.end());
        auto &dp=get(used);
        Caps caps{};caps.fill(-1);
        for(int q=0;q<64;q++){
            int wn=0,sn=0,bad=0,common=0;
            for(int i=0;i<3;i++){int v=q>>(2*i)&3;wn+=v*b.us[i];sn+=v;bad+=(v<2);common+=v*(v-1)/2;}
            if(bad>x || n-sn<0 || n-sn>30 || abs(a.w-wn)>50)continue;
            int best=dp[min(10,d-x)][n-sn][50+a.w-wn];
            if(best<0 || common+best+d<max(18-2*a.g,17-a.g))continue;
            caps[sn]=max(caps[sn],common+best);
        }
        return crossCache[key]=caps;
    }
};

int main(int argc,char**argv){
 H=stoi(argv[1]);minB=2;prepareDegrees();
 vector<vector<T>> rows(patterns.size());T t;while(cin>>t.p>>t.b>>t.h>>t.g>>t.us[0]>>t.us[1]>>t.us[2]>>t.hmax>>t.m>>t.w)rows[t.p].push_back(t);
 long long coarse=0,outsideOK=0,holeOK=0;
 for(int p=0;p<int(patterns.size());p++){
   Outside outside{H,p,{}}; External oracle{{},{},p};
   auto &rr=rows[p];
   for(int ai=0;ai<int(rr.size());ai++)for(int bi=0;bi<=ai;bi++){
     auto a=rr[ai],b=rr[bi];int bs=a.b+b.b,hs=a.h+b.h,gs=a.g+b.g,maxK=bs+H-26;
     if(gs>7||hs>3*H||a.m+b.m>min(H,maxK)||3*maxK<hs||max(a.hmax,b.hmax)>maxK)continue;
     coarse++;
     vector<int> marked(a.us.begin(),a.us.end());marked.insert(marked.end(),b.us.begin(),b.us.end());
     auto &dp=outside.possibilities(marked);if(dp.empty()||!(dp[58-bs][7-gs]&(1ull<<(3*H-hs))))continue;
     outsideOK++;
     for(int da=a.m;da<=min({H-b.m,a.h/2,a.h-a.hmax});da++)for(int db=b.m;db<=min({H-da,b.h/2,b.h-b.hmax});db++){
       int sa=a.h-2*da,sb=b.h-2*db;
       for(int crossAB=0;crossAB<=min(da,sb);crossAB++)for(int crossBA=0;crossBA<=min(db,sa);crossBA++){
          if(min(3,crossAB)+min(3,crossBA)<2)continue;
          int ordinary=max(sa-crossBA,sb-crossAB);
          int usable=da+db+ordinary;
          if(usable>min(H,maxK))continue;
          // Maximum number of cross blanks, using that the remaining graph
          // after deleting both triangles has no clean blank triangle.
          int maxCrossBlanks=bs+H-26-usable;
          if(maxCrossBlanks<0)continue;
          auto const& ba=oracle.possible(a,b,da,crossAB);
          auto const& ab=oracle.possible(b,a,db,crossBA);
          for(int x=0;x<=9;x++)if(ba[x]>=0)for(int y=max(0,9-maxCrossBlanks-x);y<=9-x;y++)if(ab[y]>=0){
            holeOK++;goto done;
          }
       }
     }
     done:;
   }
 }
 cout<<H<<" pairs "<<coarse<<" outside "<<outsideOK<<" hit "<<holeOK<<std::endl;
}
