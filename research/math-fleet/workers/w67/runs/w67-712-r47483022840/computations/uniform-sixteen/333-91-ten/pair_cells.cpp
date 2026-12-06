#include <cstdint>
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
    map<vector<int>,vector<vector<unsigned long long>>> cache;
    vector<vector<unsigned long long>> const& possibilities(vector<int> used){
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

struct T {int p,b,h,g;Triple us;int hmax,m,w;};
using Caps=uint64_t;
struct External {
    using State=array<array<array<signed char,51>,31>,11>;
    map<vector<int>,State> cache;
    map<array<int,12>,Caps> crossCache;
    int p;
    const State &get(vector<int> used) {
        sort(used.begin(),used.end());
        if(auto it=cache.find(used);it!=cache.end())return it->second;
        vector<int> other(patterns[p].begin(),patterns[p].end());
        for(int u:used)other.erase(find(other.begin(),other.end(),u));
        State dp; auto reset=[](State& s){for(auto &a:s)for(auto &b:a)b.fill(-90);};reset(dp);
        dp[0][0][25]=0;
        int num=0;
        for(int u:other){
            State next;reset(next);
            for(int m=0;m<=num;m++)for(int n=0;n<=3*num;n++)for(int w=0;w<=50;w++)if(dp[m][n][w]>=0){
                for(int r=0;r<=3;r++){
                    auto &v=next[m+(r<2)][n+r][w+r*u];
                    v=max<int>(v,dp[m][n][w]+r*(r-1)/2);
                }
            }
            dp=next;num++;
        }
        for(int m=1;m<=10;m++)for(int n=0;n<=30;n++)for(int w=0;w<=50;w++)dp[m][n][w]=max(dp[m][n][w],dp[m-1][n][w]);
        return cache[used]=dp;
    }
    const Caps& possible(const T& a,const T& b,int d,int x){
        int n=27-a.b-a.us[0]-a.us[1]-a.us[2];
        array<int,12> key{a.us[0],a.us[1],a.us[2],b.us[0],b.us[1],b.us[2],n,a.w,d,x,a.g,0};
        if(auto it=crossCache.find(key);it!=crossCache.end())return it->second;
        vector<int> used(a.us.begin(),a.us.end());used.insert(used.end(),b.us.begin(),b.us.end());
        auto &dp=get(used);
        Caps caps{};
        for(int q=0;q<64;q++){
            int wn=0,sn=0,bad=0,common=0;
            for(int i=0;i<3;i++){int v=q>>(2*i)&3;wn+=v*b.us[i];sn+=v;bad+=(v<2);common+=v*(v-1)/2;}
            if(bad>x || n-sn<0 || n-sn>30 || abs(a.w-wn)>25)continue;
            int best=dp[min(10,d-x)][n-sn][25+a.w-wn];
            if(best<0 || common+best+d<max(18-2*a.g,17-a.g))continue;
            caps|=uint64_t{1}<<q;
        }
        return crossCache[key]=caps;
    }
};

bool localPoss[64][64][10][10];
int sortedCross(int code){
    array<int,3> x{code&3,(code>>2)&3,(code>>4)&3};
    sort(x.begin(),x.end());
    return x[0]+4*x[1]+16*x[2];
}
void sixRestrictions(){
    vector<int> tris, fours;
    for(int s=0;s<64;s++){
        if(popcount(unsigned(s))==3 && s!=7 && s!=56) tris.push_back(s);
        if(popcount(unsigned(s))==4) fours.push_back(s);
    }
    for(int mat=0;mat<19683;mat++){
        int src[6]{},z=mat;
        for(int i=0;i<3;i++)for(int j=3;j<6;j++){
            int v=z%3;z/=3;
            if(v==1)src[i]|=1<<j;
            if(v==2)src[j]|=1<<i;
        }
        int a=sortedCross(popcount(unsigned(src[0]))+4*popcount(unsigned(src[1]))+16*popcount(unsigned(src[2])));
        int b=sortedCross(popcount(unsigned(src[3]))+4*popcount(unsigned(src[4]))+16*popcount(unsigned(src[5])));
        int doubleA=0,allowed=0;vector<int> clauses;
        for(int i=0;i<18;i++){
            int t=tris[i];if(popcount(unsigned(t&7))==2)doubleA|=1<<i;
            bool fork=false;
            for(int j=0;j<6;j++)if((t>>j&1)&&popcount(unsigned(src[j]&t))==2)fork=true;
            if(!fork)allowed|=1<<i;
        }
        for(int s:fours){
            bool fork=false;for(int j=0;j<6;j++)if((s>>j&1)&&popcount(unsigned(src[j]&s))>=2)fork=true;
            if(!fork){
                int mask=0;for(int i=0;i<18;i++)if((allowed>>i&1)&&!(tris[i]&~s))mask|=1<<i;
                clauses.push_back(mask);
            }
        }
        int ACap=popcount(unsigned(doubleA&allowed)),BCap=popcount(unsigned(~doubleA&allowed));
        auto rec=[&](auto&& self,int mask)->void{
            int c=0;for(int z:clauses)if(!(z&mask)){c=z;break;}
            if(c){while(c){int bit=c&-c;c-=bit;self(self,mask|bit);}return;}
            int A=popcount(unsigned(doubleA&mask)),B=popcount(unsigned(~doubleA&mask));
            for(int x=A;x<=ACap;x++)for(int y=B;y<=BCap;y++)localPoss[b][a][x][y]=true;
        };
        rec(rec,0);
    }
}

int crossTotal[64]; bool matrices[64][64];
void makeMatrices(){
 for(int a=0;a<64;a++)for(int b=0;b<64;b++){
  array<int,3> x{a&3,(a>>2)&3,(a>>4)&3}, y{b&3,(b>>2)&3,(b>>4)&3};
  crossTotal[a]=x[0]+x[1]+x[2];sort(x.rbegin(),x.rend());sort(y.rbegin(),y.rend());bool ok=true;
  for(int i=0;i<=3;i++)for(int j=0;j<=3;j++){int n=0;for(int k=0;k<i;k++)n+=x[k];for(int k=0;k<j;k++)n+=y[k];if(n>3*(i+j)-i*j)ok=false;} matrices[a][b]=ok;
 }
}
int main(int argc,char**argv){
 H=stoi(argv[1]);minB=2;prepareDegrees();makeMatrices();sixRestrictions();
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
          for(auto ba0=ba;ba0;ba0&=ba0-1)for(auto ab0=ab;ab0;ab0&=ab0-1){int q=countr_zero(ba0),r=countr_zero(ab0), x=crossTotal[q],y=crossTotal[r];if(!localPoss[sortedCross(q)][sortedCross(r)][crossAB][crossBA] || !matrices[q][r] || x+y<9-maxCrossBlanks)continue;
            holeOK++;
            cout<<p<<" "<<a.b<<" "<<a.h<<" "<<a.g<<" "<<a.us[0]<<" "<<a.us[1]<<" "<<a.us[2]<<" "<<a.hmax<<" "<<a.m<<" "<<a.w<<" "<<b.b<<" "<<b.h<<" "<<b.g<<" "<<b.us[0]<<" "<<b.us[1]<<" "<<b.us[2]<<" "<<b.hmax<<" "<<b.m<<" "<<b.w<<" "<<da<<" "<<db<<" "<<crossAB<<" "<<crossBA<<" "<<usable<<" "<<maxCrossBlanks<<" "<<q<<" "<<r<<'\n';
          }
       }
     }
     done:;
   }
 }
 cerr<<H<<" pairs "<<coarse<<" outside "<<outsideOK<<" hit "<<holeOK<<std::endl;
}
