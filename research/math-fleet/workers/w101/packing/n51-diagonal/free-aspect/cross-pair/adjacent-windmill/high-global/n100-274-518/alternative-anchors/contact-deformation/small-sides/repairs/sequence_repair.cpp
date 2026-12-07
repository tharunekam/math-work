#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct State {
    vector<int> a,b;
    array<int,101> rot{};
    array<int,101> x{},y{},parentx{},parenty{};
    vector<int> frontier;
    int W=0,H=0;
    double energy=0;
};
void evaluate(State& s,int S) {
    int n=s.a.size(); array<int,101> order{};
    for(int i=0;i<n;++i) order[s.b[i]]=i;
    int xmax=0,ymax=0,penalty=0;s.W=s.H=0;
    array<pair<int,int>,101> fx{},fy{};
    for(int k:s.a){
        int u=order[k]+1,v=n+1-u;
        pair<int,int> xx{}, yy{};
        for(int z=u-1;z;z-=z&-z) xx=max(xx,fx[z]);
        for(int z=v-1;z;z-=z&-z) yy=max(yy,fy[z]);
        s.x[k]=xx.first;s.y[k]=yy.first;s.parentx[k]=xx.second;s.parenty[k]=yy.second;
        int right=xx.first+k+s.rot[k],top=yy.first+k+1-s.rot[k];
        for(int z=u;z<=n;z+=z&-z) fx[z]=max(fx[z],pair<int,int>{right,k});
        for(int z=v;z<=n;z+=z&-z) fy[z]=max(fy[z],pair<int,int>{top,k});
        if(s.W<right){s.W=right;xmax=k;}if(s.H<top){s.H=top;ymax=k;}
        penalty+=max(0,right-S)+max(0,top-S);
    }
    int ex=max(0,s.W-S),ey=max(0,s.H-S);
    s.energy=ex+ey+0.16*max(ex,ey)+.07*penalty;
    s.frontier.clear();
    if(ex)for(int k=xmax;k;k=s.parentx[k])s.frontier.push_back(k);
    if(ey)for(int k=ymax;k;k=s.parenty[k])s.frontier.push_back(k);
}
void save(const State& s,int id,int skip,int turn,int step) {
    ofstream out("seq-native-"+to_string(id)+"-"+to_string(skip)+".json");
    out<<"{\"inventory\":"<<id<<",\"holdout\":"<<skip<<",\"restart\":"<<turn<<",\"step\":"<<step<<",\"W\":"<<s.W<<",\"H\":"<<s.H<<",\"tiles\":[";
    bool comma=false;for(int k:s.a){if(comma)out<<",";out<<"["<<k<<","<<s.x[k]<<","<<s.y[k]<<","<<k+s.rot[k]<<","<<k+1-s.rot[k]<<"]";comma=true;}out<<"]}\n";
}
int main(int argc,char**argv){
 if(argc!=5)return 2;int id=stoi(argv[1]),skip=stoi(argv[2]),turns=stoi(argv[3]),steps=stoi(argv[4]);ifstream in("seq-start-"+to_string(id)+".in");
 int n;in>>n;State seed;for(int i=0,k;i<n;++i){in>>k;if(k!=skip)seed.a.push_back(k);}for(int i=0,k;i<n;++i){in>>k;if(k!=skip)seed.b.push_back(k);}for(auto&v:seed.rot)in>>v;
 if(!in)return 2;
 mt19937_64 rng(2311403+id*9613+skip*77);
 auto r=[&](){return generate_canonical<double,53>(rng);};auto ri=[&](int n){return int(rng()%n);};
 evaluate(seed,470);State best=seed;int len=best.a.size();
 for(int t=0;t<turns&&(!best.frontier.empty());++t){
   State cur=(t==0||r()<.8)?best:seed;
   for(int step=0;step<steps&&!best.frontier.empty();++step){
     State next=cur;const int k=r()<.57?cur.frontier[ri(cur.frontier.size())]:cur.a[ri(len)];
     double choice=r();if(choice<.13)next.rot[k]^=1;else {
       auto& p=r()<.5?next.a:next.b;auto& q=&p==&next.a?next.b:next.a;
       int a=find(p.begin(),p.end(),k)-p.begin();
       int b=r()<.69?clamp(a+(ri(2)?1:-1)*(1+ri(5)),0,len-1):ri(len);
       if(a==b)continue;int k2=p[b];
       if(choice<.37)swap(p[a],p[b]);else if(choice<.68){p.erase(p.begin()+a);p.insert(p.begin()+b,k);}
       else if(choice<.85){swap(p[a],p[b]);int i=find(q.begin(),q.end(),k)-q.begin(),j=find(q.begin(),q.end(),k2)-q.begin();swap(q[i],q[j]);}
       else if(choice<.94){reverse(p.begin()+min(a,b),p.begin()+max(a,b)+1);}
       else{p.erase(p.begin()+a);p.insert(p.begin()+b,k);int i=find(q.begin(),q.end(),k)-q.begin();q.erase(q.begin()+i);q.insert(q.begin()+ri(len),k);}
     }evaluate(next,470);double temp=(2.8+(t%5)*.7)*exp(-5.*step/steps),diff=next.energy-cur.energy;
     if(diff<=0||r()<exp(-diff/temp))cur=move(next);
     if(cur.energy<best.energy){best=cur;save(best,id,skip,t,step);}
   }
 }
 save(best,id,skip,turns,steps);cerr<<id<<" "<<skip<<" "<<best.W<<" "<<best.H<<"\n";
}