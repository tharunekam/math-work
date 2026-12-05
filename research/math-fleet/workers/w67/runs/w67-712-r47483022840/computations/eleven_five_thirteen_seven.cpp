#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
vector<int> p, caps;
vector<uint64_t> hits;
uint64_t leaves=0, positive=0;
void rec(int start,int b,uint64_t cover){
 if(!b){++leaves;positive+=(cover==((1ULL<<caps.size())-1));return;}
 for(int i=start;i<=(int)p.size()-b;++i)rec(i+1,b-1,cover|hits[i]);
}
int main(){vector<int> base{7,25,42,76,112,146,164,193,276,289,322,392,448};
 for(int q=0;q<512;++q){if(__builtin_popcount((unsigned)q)==2)p.push_back(q);if(__builtin_popcount((unsigned)q)==4){bool has=false;for(int t:base)if((t&q)==t)has=true;if(!has)caps.push_back(q);}}
 for(int x:p){uint64_t h=0;for(int j=0;j<(int)caps.size();++j)if((x&caps[j])==x)h|=1ULL<<j;hits.push_back(h);}
 rec(0,7,0);cout<<"caps "<<caps.size()<<" subsets "<<leaves<<" positive "<<positive<<"\n";
}
