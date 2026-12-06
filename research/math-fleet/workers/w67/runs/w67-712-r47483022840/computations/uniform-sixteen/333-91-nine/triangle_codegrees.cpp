#include "local.hpp"
struct T {int p,b,h,g;Triple us;int hmax,m,w;};
int main(int argc,char**argv){H=stoi(argv[1]);minB=2;prepareDegrees();T t;
using S=array<array<array<signed char,101>,40>,14>;
map<array<int,4>,S> cache;
while(cin>>t.p>>t.b>>t.h>>t.g>>t.us[0]>>t.us[1]>>t.us[2]>>t.hmax>>t.m>>t.w){
 auto key=array<int,4>{t.p,t.us[0],t.us[1],t.us[2]};auto it=cache.find(key);
 if(it==cache.end()){vector<int> v(patterns[t.p].begin(),patterns[t.p].end());
 for(int x:t.us)v.erase(find(v.begin(),v.end(),x));
 S dp;auto reset=[](S& dp){for(auto& a:dp)for(auto &b:a)b.fill(-90);};reset(dp);dp[0][0][50]=0;
 int count=0;for(int u:v){S next;reset(next);for(int m=0;m<=count;m++)for(int n=0;n<=3*count;n++)for(int w=0;w<=100;w++)if(dp[m][n][w]>=0)for(int r=0;r<=3;r++){
 int tw=w+r*u;if(tw<0||tw>100)abort();auto &val=next[m+(r<2)][n+r][tw];val=max<int>(val,dp[m][n][w]+r*(r-1)/2);}dp=next;count++;}
 for(int m=1;m<=13;m++)for(int n=0;n<=39;n++)for(int w=0;w<=100;w++)dp[m][n][w]=max(dp[m][n][w],dp[m-1][n][w]);it=cache.emplace(key,dp).first;
 }int n=27-t.b-t.us[0]-t.us[1]-t.us[2];int d=t.m;
 for(;d<=min(t.h/2,t.h-t.hmax);d++){int cm=it->second[d][n][50+t.w];if(cm>=0&&cm+d>=max(18-2*t.g,17-t.g))break;}
 if(d>min(t.h/2,t.h-t.hmax))continue;
 cout<<t.p<<" "<<t.b<<" "<<t.h<<" "<<t.g<<" "<<t.us[0]<<" "<<t.us[1]<<" "<<t.us[2]<<" "<<t.hmax<<" "<<d<<" "<<t.w<<'\n';}
}