#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Prime{
    uint32_t p=0;
    vector<uint32_t> y;
    vector<uint8_t> symbol;
    vector<uint8_t> unique;
};
uint32_t get32(ifstream& in){uint32_t z;in.read(reinterpret_cast<char*>(&z),sizeof(z));return z;}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    ofstream pairs(argv[2]);
    ifstream in(argv[1],ios::binary);
    auto n=get32(in), levels=get32(in);
    vector<Prime> primes(levels);
    for(auto& q:primes){
        q.p=get32(in); auto g=get32(in);q.y.resize(n);
        in.read(reinterpret_cast<char*>(q.y.data()),n*sizeof(uint32_t));if(!in)throw runtime_error("table");
        q.symbol.resize(q.p);uint64_t a=1;
        for(uint32_t j=0;j<q.p-1;j++){q.symbol[a]=j%3;a=a*g%q.p;}
        vector<uint32_t> count(q.p);
        for(auto v:q.y)count[v]++;
        for(auto v:q.y)q.unique.push_back(count[v]==1);
    }
    vector<pair<uint64_t,uint32_t>> keys(n);
    uint64_t collisions=0,minused=levels;
    for(uint32_t i=0;i<n;i++){
        for(uint32_t j=0;j<n;j++)keys[j]={0,j};
        unsigned c=0;
        for(auto& q:primes){
            if(!q.unique[i])continue;
            for(uint32_t j=0;j<n;j++){
                auto t=q.y[j]+q.p-q.y[i];if(t>=q.p)t-=q.p;
                keys[j].first=3*keys[j].first+q.symbol[t];
            }
            if(++c==24)break;
        }
        if(c<16)throw runtime_error("too few good local symbols");
        minused=min<uint64_t>(minused,c);keys[i].first=UINT64_MAX;
        sort(keys.begin(),keys.end());
        for(uint32_t a=0;a<n;){
            uint32_t b=a+1;while(b<n&&keys[b].first==keys[a].first)b++;
            if(b-a>=2)for(uint32_t j=a;j+1<b;j++)for(uint32_t k=j+1;k<b;k++)pairs<<i<<" "<<keys[j].second<<" "<<keys[k].second<<"\n";
            if(b-a>=3)for(uint32_t j=a;j+2<b;j++)for(uint32_t k=j+1;k+1<b;k++)for(uint32_t l=k+1;l<b;l++){
                cout<<i<<" "<<keys[j].second<<" "<<keys[k].second<<" "<<keys[l].second<<"\n";collisions++;
            }
            a=b;
        }
    }
    cerr<<"vertices "<<n<<" ordered pivot-column pairs "<<uint64_t(n)*(n-1)<<" minimum usable primes "<<minused<<" candidate triples "<<collisions<<"\n";
}
