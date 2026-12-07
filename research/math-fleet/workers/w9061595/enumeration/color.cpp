// Witness an 11-coloring by a relabeled cyclic coloring of all two-blocks,
// then try compatible colors on just the triple blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
constexpr int N=11,All=(1<<N)-1;
using Key=array<unsigned char,18>;
using Perm=array<unsigned char,11>;
using Triple=array<unsigned char,3>;
array<Triple,165> triples;

struct Match {
    int d;
    const Key& key;
    array<unsigned short,11> allowed{};
    array<unsigned char,18> color{};
    array<unsigned short,18> mask{};
    Match(int size,const Key&k):d(size),key(k){}
    bool solve(unsigned todo){
        if(!todo)return true;
        int best=-1,intmin=12,choices=0;
        for(unsigned left=todo;left;left &= left-1){
            int i=__builtin_ctz(left);
            auto t=triples[key[i]];
            unsigned a=allowed[t[0]]&allowed[t[1]]&allowed[t[2]];
            int n=__builtin_popcount(a);
            if(n==0)return false;
            if(n<intmin){best=i;intmin=n;choices=a;}
        }
        auto t=triples[key[best]];
        for(int remaining=choices;remaining;remaining&=remaining-1){
            int bit=remaining&-remaining;
            for(auto v:t)allowed[v]^=bit;
            color[best]=__builtin_ctz(bit);
            if(solve(todo^(1U<<best)))return true;
            for(auto v:t)allowed[v]^=bit;
        }
        return false;
    }
    bool try_perm(const Perm& p){
        for(int i=0;i<N;i++)allowed[i]=1<<((2*p[i])%N);
        for(int j=0;j<d;j++){
            auto t=triples[key[j]];
            for(int i=0;i<3;i++){
                int a=t[i],b=t[(i+1)%3];int mask=1<<((p[a]+p[b])%N);
                allowed[a]|=mask;allowed[b]|=mask;
            }
        }
        return solve((1U<<d)-1);
    }
};
int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: color directory layer [attempts]\n";return 2;}
    string dir=argv[1];int d=atoi(argv[2]),maxtries=argc>3?atoi(argv[3]):1200;
    int k=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)
        triples[k++]={(unsigned char)a,(unsigned char)b,(unsigned char)c};
    ifstream f(dir+"/layer-"+to_string(d)+".bin",ios::binary);
    ofstream g(dir+"/color-"+to_string(d)+".bin",ios::binary);
    ofstream failures(dir+"/failed-"+to_string(d)+".bin",ios::binary);
    vector<Perm> permutations(maxtries);mt19937 rng(595);
    Perm p; iota(p.begin(), p.end(),0);
    for(auto&perm:permutations){perm=p;shuffle(p.begin(),p.end(),rng);}
    Key key;int count=0,maxused=0,miss=0;long long sum=0;
    while(f.read(reinterpret_cast<char*>(key.data()),key.size())){
        Match m(d,key);int used=0;
        for(const auto&order:permutations){used++;if(m.try_perm(order))break;}
        bool ok=m.try_perm(permutations[used-1]);
        if(!ok){miss++;failures.write(reinterpret_cast<char*>(key.data()),key.size());}
        uint32_t index=ok?used-1:UINT32_MAX;
        g.write(reinterpret_cast<char*>(&index),4);
        if(ok)g.write(reinterpret_cast<char*>(m.color.data()),d);
        else {Key blank{};g.write(reinterpret_cast<char*>(blank.data()),d);}
        maxused=max(maxused,used);sum+=used;count++;
    }
    if(d==0){ofstream t(dir+"/orders.bin",ios::binary);for(auto&order:permutations)t.write(reinterpret_cast<char*>(order.data()),order.size());}
    cout<<d<<" "<<count<<" failed "<<miss<<" max "<<maxused<<" sum "<<sum<<endl;
}
