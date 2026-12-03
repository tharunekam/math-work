// Enumerate normalized small red sets whose AP3 closure forces another red.
// Integer coordinates are translated into a generously padded bitset.
#include <array>
#include <bitset>
#include <cmath>
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
using namespace std;
constexpr int N=768,O=285;
using B=bitset<N>;
int span=60,K=5;
long long visited=0,forced_any=0,contradictions=0,early=0;
vector<int> seed{0};
struct Witness {int start,step,red;};
bool valid(const vector<int>& rs) {
    for (int i=0;i<int(rs.size());++i)for (int j=i+1;j<int(rs.size());++j) {
        if(binary_search(rs.begin()+j+1,rs.end(),2*rs[j]-rs[i]))return false;
    }
    return true;
}
void check(int scale) {
    ++visited;
    vector<int> reds;B seen;B blue;
    int lo=N,hi=0;
    auto addblue=[&](int x){if(x+O>=0&&x+O<N){blue.set(x+O);lo=min(lo,x+O);hi=max(hi,x+O);}};
    auto addred=[&](int w){
        for(int x:reds){addblue(2*x-w);addblue(2*w-x);if((x+w)%2==0)addblue((x+w)/2);}
        seen.set(w+O);reds.push_back(w);
    };
    for(int x:seed)addred(scale*x);
    vector<Witness> trace;
    B force;
    for (int iter=0;iter<18;++iter) {
        bool event=false;force.reset();
        const auto previous=trace.size();
        const int maxd=(hi-lo)/15;
        for(int d=1;d<=maxd;++d) {
            B b2=blue&(blue>>d);
            if(b2.count()<14)continue;
            B b4=b2&(b2>>(2*d));B b8=b4&(b4>>(4*d));
            B b16=b8&(b8>>(8*d));
            // A length-17 with at most one hole must leave a length-eight run.
            if(b8.none())continue;
            B z,one;z.set();one.set();
            for(int j=0;j<17;++j){B v=blue>>(j*d);one=(one&v)|z;z&=v;}
            for(int a=lo-d;a<=hi-15*d;++a) {
                if(a<0||a+16*d>=N||!one[a])continue;
                int missing=-1;
                for(int j=0;j<17;++j)if(!blue[a+j*d]){missing=a+j*d;break;}
                if(missing<0) {
                    if(iter==0) ++early;
                    trace.resize(previous);
                    trace.push_back({a-O,d,-10000});
                    if(iter>0)++contradictions;
                    cout<<(iter==0?"D":"S");for(int x:seed)cout<<" "<<scale*x;
                    cout<<" |";for(auto v:trace)cout<<" "<<v.start<<","<<v.step<<","<<v.red;cout<<"\n";
                    return;
                }
                if(!seen[missing]) {force.set(missing);trace.push_back({a-O,d,missing-O});event=true;}
            }
        }
        if(!event)break;
        if(!iter)++forced_any;
        for(int i=0;i<N;++i)if(force[i]){
            if (blue[i]) {
                ++contradictions;
                cout<<"S";for(int x:seed)cout<<" "<<scale*x;
                cout<<" |";for(auto v:trace)cout<<" "<<v.start<<","<<v.step<<","<<v.red;
                cout<<" conflict-red "<<i-O<<"\n";return;
            }
            addred(i-O);
        }
    }
}
void rec(int next) {
    if(int(seed.size())==K){
        if(accumulate(seed.begin(),seed.end(),0,[](int a,int b){return gcd(a,b);})!=1)return;
        vector<int> mir;for(auto i=seed.rbegin();i!=seed.rend();++i)mir.push_back(seed.back()-*i);
        if(mir<seed)return;
        check(1);check(2);return;
    }
    for(int x=next;x<=span;++x){
        bool ok=true;for(int j:seed)if(binary_search(seed.begin(),seed.end(),2*j-x)){ok=false;break;}
        if(ok){seed.push_back(x);rec(x+1);seed.pop_back();}
    }
}
int main(int argc,char**argv) {
    if(argc!=3)return 1;span=stoi(argv[1]);K=stoi(argv[2]);rec(1);
    cerr<<"span "<<span<<" seeds "<<K<<" normalized_scaled "<<visited<<" forced "<<forced_any<<" initial_conflict "<<early<<" multistage_conflict "<<contradictions<<"\n";
}
