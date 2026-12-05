#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int n=2187, bound=27;
static int16_t plus3[n][n], neg3[n], canon[n], delta[n][n];
struct Triple {int a,b,c;};
struct Closure {
    int mark[n]{},epoch=0,points[28]{},count=0;
    vector<Triple> proof;
    void begin(int a,int b,int c) {
        if(a==b || a==c || b==c) throw runtime_error("repeated seed");
        ++epoch; count=0; proof.clear();
        for(int z:{a,b,c}){points[count++]=z;mark[z]=epoch;}
    }
    int check(const array<int,n>& sums,bool record) {
        bool complete=true;
        for(int i=1;i<count;i++) for(int j=0;j<i;j++) {
            int x=points[j],y=points[i],s=sums[delta[x][y]];
            if(s<0){complete=false;continue;}
            int z=plus3[s][neg3[plus3[x][y]]];
            if(z==x || z==y)throw runtime_error("degenerate signed assignment");
            if(mark[z]==epoch)continue;
            mark[z]=epoch;points[count++]=z;
            if(record)proof.push_back({x,y,z});
            if(count>bound)return 1;
        }
        return complete && 3<count && count<bound?2:0;
    }
};
int main(int argc,char**argv) {
    if(argc!=4){cerr<<"usage: scanner initial.txt cases.txt receipt.txt\n";return 2;}
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)plus3[a][b]=3*plus3[a/3][b/3]+(a+b)%3;
    for(int a=0;a<n;a++){neg3[a]=plus3[a][a];canon[a]=min(a,int(neg3[a]));}
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)delta[a][b]=canon[plus3[a][neg3[b]]];
    array<int,n> initial;initial.fill(-1);int d,s;ifstream baseline(argv[1]);
    while(baseline>>d>>s){if(initial[d]!=-1)throw runtime_error("duplicate baseline");initial[d]=s;}
    if(count_if(initial.begin(),initial.end(),[](int s){return s>=0;})!=109)throw runtime_error("baseline count");
    ifstream cases(argv[2]);ofstream out(argv[3]);int id,h,t;Closure c;int rejected=0,total=0;long long calls=0;
    while(cases>>id>>h>>t) {
        if(id!=total++)throw runtime_error("nonsequential case id");
        array<int,n> sums=initial;vector<int> newAxes;
        for(int j=0;j<13;j++){if(!(cases>>d>>s))throw runtime_error("partial signed table");
            if(sums[d]>=0&&sums[d]!=s)throw runtime_error("incompatible vectors");
            if(sums[d]<0)newAxes.push_back(d);
            sums[d]=s;
        }
        int ans=0,axis=-1,y=-1;
        for(int a:newAxes) {
            for(int k=1;k<n;k++){if(k==a)continue; c.begin(0,a,k);++calls;ans=c.check(sums,false);
                if(ans){axis=a;y=k;break;}}
            if(ans)break;
        }
        out<<id<<" "<<h<<" "<<t<<" "<<ans;
        if(ans){++rejected;c.begin(0,axis,y);if(c.check(sums,true)!=ans)throw runtime_error("unstable");
          out<<" "<<axis<<" "<<y<<" "<<c.count<<" "<<c.proof.size();
          for(auto q:c.proof)out<<" "<<q.a<<" "<<q.b<<" "<<q.c;}
        out<<"\n";
        if(total%40==0){out.flush();cerr<<"checked "<<total<<" rejected "<<rejected<<"\n";}
    }
    cout<<"local signed models "<<total<<" physical rejections "<<rejected<<" seed closures "<<calls<<"\n";
    if(total!=766)return 3;
}

