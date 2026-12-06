// Compress a previously generated binary tree by independently checking the exact
// single-lane semantics of the certified bit-parallel verifier at candidate leaves.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=218;
struct Bits {
    array<uint64_t,4> w{};
    void add(int i){if(i>=0&&i<N)w[i/64]|=1ull<<(i%64);}
    bool member(int i)const{return (w[i/64]>>(i%64))&1;}
    bool intersects(const Bits& b)const{return (w[0]&b.w[0])||(w[1]&b.w[1])||(w[2]&b.w[2])||(w[3]&b.w[3]);}
    bool operator==(const Bits& b)const{return w==b.w;}
    Bits minus(const Bits& b)const{Bits r;for(int i=0;i<4;i++)r.w[i]=w[i]&~b.w[i];return r;}
    int count()const{return __builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2])+__builtin_popcountll(w[3]);}
    int first()const{for(int i=0;i<4;i++)if(w[i])return 64*i+__builtin_ctzll(w[i]);return N;}
};
struct State {Bits red,blue;};
vector<Bits> wins;vector<int> rounds;
// False means the original checker has definitely generated a red/blue conflict.
bool advance(State& s,int rounds){
    if(s.red.intersects(s.blue))return false;
    for(int t=0;t<rounds;t++){
        const Bits ro=s.red,bo=s.blue;array<int,N> rs;int nr=0;
        for(int i=0;i<4;i++)for(auto x=ro.w[i];x;x&=x-1)rs[nr++]=64*i+__builtin_ctzll(x);
        for(int i=0;i<nr;i++)for(int j=0;j<i;j++){
            int a=rs[i],b=rs[j];s.blue.add(2*a-b);s.blue.add(2*b-a);if(!((a+b)&1))s.blue.add((a+b)/2);
        }
        if(ro.intersects(s.blue))return false;
        for(const auto& w:wins){
            if(ro.intersects(w))continue;
            Bits u=w.minus(s.blue);int count=u.count();
            if(count==0)return false;
            if(count==1)s.red.add(u.first());
        }
        if(s.red==ro && s.blue==bo)break;
    }
    return true;
}
int pick(const State&s){int p=N;
    for(const auto& w:wins)if(!s.red.intersects(w)){Bits u=w.minus(s.blue);if(u.count()==2)p=min(p,u.first());}
    if(p==N)for(int i=0;i<N;i++)if(!s.red.member(i)&&!s.blue.member(i))return i;
    return p;
}
bool closes(State s,int stage){if(!advance(s,rounds[stage]))return true;if(stage+1==int(rounds.size()))return false;
    int p=pick(s);if(p==N)return false;State r=s;r.red.add(p);s.blue.add(p);
    return closes(r,stage+1)&&closes(s,stage+1);
}
vector<uint8_t> selectors,output;vector<int> stops;size_t tests=0,failures=0;int threshold=0;
int parse(int i){if(i<0||i>=int(selectors.size()))throw runtime_error("bad code");if(selectors[i]==255)return stops[i]=i+1;return stops[i]=parse(parse(i+1));}
void compact(int i,State s){
    int p=selectors[i];
    if(p==255 || stops[i]-i<=threshold){++tests;if(closes(s,0)){output.push_back(255);return;}}
    if(p==255){++failures;output.push_back(254);return;}
    output.push_back(p);State r=s;r.red.add(p);s.blue.add(p);compact(i+1,r);compact(stops[i+1],s);
}
int main(int argc,char**argv){if(argc<6||argc>16){cerr<<"units in.tree out.tree subtree_limit rounds0 rounds1 rounds2 rounds3\n";return 1;}
    for(int d=1;14*d<N;d++)for(int a=0;a+14*d<N;a++){Bits w;for(int k=0;k<15;k++)w.add(a+k*d);wins.push_back(w);}
    State state;ifstream u(argv[1]);int x,b;while(u>>x>>b)(b==1?state.red:state.blue).add(x);
    ifstream f(argv[2],ios::binary);selectors.assign(istreambuf_iterator<char>(f),istreambuf_iterator<char>());stops.resize(selectors.size());if(parse(0)!=int(selectors.size()))throw runtime_error("trailing decisions");
    threshold=stoi(argv[4]);for(int i=5;i<argc;i++)rounds.push_back(stoi(argv[i]));compact(0,state);
    ofstream o(argv[3],ios::binary);o.write(reinterpret_cast<char*>(output.data()),output.size());
    cout<<"initial "<<selectors.size()<<" compact "<<output.size()<<" tested "<<tests<<" leaves without closure "<<failures<<'\n';return failures?2:0;
}
