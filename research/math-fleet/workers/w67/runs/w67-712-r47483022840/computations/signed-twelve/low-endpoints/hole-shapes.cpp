// Classify the shapes of all low-hole orientations on an ordinary roster.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;

struct Census {
    int n, limit, edges, required, ordinaryCount;
    vector<array<int,3>> triples;
    vector<bool> ordinary;
    vector<vector<pair<int,int>>> domains;
    vector<vector<int>> maximum;
    vector<int> rows, allowed;
    map<tuple<int,int,string>,uint64_t>& counts;
    uint64_t nodes=0;
    Census(int n_,int h,const string& word,map<tuple<int,int,string>,uint64_t>& c):
        n(n_),limit(h),counts(c) {
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)triples.push_back({i,j,k});
        if(word.size()!=triples.size())abort();
        for(char x:word)ordinary.push_back(x=='1');
        ordinaryCount=count(ordinary.begin(),ordinary.end(),true);
        required=int(triples.size())-ordinaryCount-limit;
        int full=(1<<n)-1;
        rows.assign(n,0);allowed.resize(n);domains.resize(n);maximum.assign(n,vector<int>(1<<n));
        for(int v=0;v<n;v++) {
            vector<int> pairs;
            for(size_t i=0;i<triples.size();i++) if(ordinary[i]){
                int mask=0;for(int a:triples[i])mask|=1<<a;
                if(mask&(1<<v))pairs.push_back(mask^(1<<v));
            }
            allowed[v]=full^(1<<v);
            for(int m=0;m<=full;m++){
                if(m&(1<<v))continue;
                int d=__builtin_popcount((unsigned)m),f=d*(d-1)/2;
                bool legal=none_of(pairs.begin(),pairs.end(),[&](int p){return (p&m)==p;});
                if(legal){
                    maximum[v][m]=f;
                    if(d!=1)domains[v].push_back({m,f});
                }else{
                    for(int s=m;s;s&=s-1)maximum[v][m]=max(maximum[v][m],maximum[v][m^(s&-s)]);
                }
            }
            sort(domains[v].begin(),domains[v].end(),[](auto a,auto b){return a.second>b.second;});
        }
    }
    string shape(const vector<array<int,3>>& holes){
        int k=holes.size();vector<int> perm(k);
        for(int i=0;i<k;i++)perm[i]=i;
        string best;
        do{
            vector<int> flag(n);
            for(int i=0;i<k;i++)for(int v:holes[i])flag[v]|=1<<perm[i];
            sort(flag.begin(),flag.end());ostringstream out;bool first=true;
            for(int x:flag)if(x){if(!first)out<<',';out<<x;first=false;}
            string s=out.str();if(best.empty()||s<best)best=s;
        }while(next_permutation(perm.begin(),perm.end()));
        return best;
    }
    void record(){
        vector<array<int,3>> holes;
        for(size_t i=0;i<triples.size();i++)if(!ordinary[i]){
            auto [a,b,c]=triples[i];
            bool fork=((rows[a]&(1<<b))&&(rows[a]&(1<<c)))||
                      ((rows[b]&(1<<a))&&(rows[b]&(1<<c)))||
                      ((rows[c]&(1<<a))&&(rows[c]&(1<<b)));
            if(!fork)holes.push_back(triples[i]);
        }
        if(int(holes.size())>limit)abort();
        counts[{ordinaryCount,int(holes.size()),shape(holes)}]++;
    }
    void search(int open,int forks){
        nodes++;
        int upper=forks;
        for(int s=open;s;s&=s-1){int i=__builtin_ctz((unsigned)s);upper+=maximum[i][allowed[i]];}
        if(upper<required)return;
        if(!open){record();return;}
        int choice=-1;size_t best=~size_t(0);
        for(int s=open;s;s&=s-1){
            int i=__builtin_ctz((unsigned)s),lo=required-upper+maximum[i][allowed[i]];
            size_t size=0;for(auto [m,f]:domains[i]){if(f<lo)break;if(!(m&~allowed[i]))size++;}
            if(size<best){choice=i;best=size;}
        }
        int v=choice,others=open^(1<<v),floor=required-upper+maximum[v][allowed[v]];
        for(auto [m,f]:domains[v]){
            if(f<floor)break;
            if(m&~allowed[v])continue;
            int delta=0;
            for(int a=m&others;a;a&=a-1){int j=__builtin_ctz((unsigned)a);if(allowed[j]&(1<<v)){allowed[j]^=1<<v;delta|=1<<j;}}
            rows[v]=m;search(others,forks+f);
            for(int a=delta;a;a&=a-1)allowed[__builtin_ctz((unsigned)a)]|=1<<v;
        }
    }
};

int main(int argc,char**argv){
    if(argc!=3)return 2;
    int n=atoi(argv[1]),limit=atoi(argv[2]);
    map<tuple<int,int,string>,uint64_t> counts;string word;uint64_t nodes=0,parents=0;
    while(cin>>word){Census c(n,limit,word,counts);c.search((1<<n)-1,0);nodes+=c.nodes;parents++;}
    for(auto const& [key,count]:counts){auto[e,h,p]=key;cout<<e<<'\t'<<h<<'\t'<<p<<'\t'<<count<<'\n';}
    cerr<<"parents="<<parents<<" nodes="<<nodes<<" distinct_edge_shape_pairs="<<counts.size()<<'\n';
}
