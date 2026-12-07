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

static unsigned long long testedRows=0, triedIn=0, grown=0;
void extend(const string&word,const vector<int>&rows,const vector<array<int,3>>&holes);
struct Census {
    string source;
    int n, limit, edges, required, ordinaryCount;
    vector<array<int,3>> triples;
    vector<bool> ordinary;
    vector<vector<pair<int,int>>> domains;
    vector<vector<int>> maximum;
    vector<int> rows, allowed;
    map<tuple<int,int,string>,uint64_t>& counts;
    uint64_t nodes=0;
    Census(int n_,int h,const string& word,map<tuple<int,int,string>,uint64_t>& c):
        source(word),n(n_),limit(h),counts(c) {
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
                    domains[v].push_back({m,f});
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
        if(holes.size()!=3)return;
        auto k=shape(holes);
        if(k!="1,1,1,2,4,6,6" && k!="1,1,2,2,4,5,6")return;
        counts[{ordinaryCount,3,k}]++;extend(source,rows,holes);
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


void extend(const string&word,const vector<int>&row,const vector<array<int,3>>&holes){
    testedRows++;
    const int n=10, full=(1<<n)-1;
    int inc[n]{},d[n]{},hd[n]{},ordinaryDegree[n]{},cost[n]{};
    vector<array<int,3>> ordinary;
    for(auto t:holes)for(int a:t)hd[a]++;
    int at=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++)
        if(word[at]=='1'){ordinary.push_back({i,j,k});ordinaryDegree[i]++;ordinaryDegree[j]++;ordinaryDegree[k]++;}
    for(int i=0;i<n;i++){
        int target=(hd[i]==0?25:(hd[i]==1?27:28));
        cost[i]=n-1-(target-ordinaryDegree[i]);if(cost[i]<0)return;
        d[i]=__builtin_popcount((unsigned)row[i]);
        for(int j=0;j<n;j++)if(row[i]>>j&1)inc[j]|=1<<i;
    }
    int sum[1<<n]{};
    for(int I=0;I<=full;I++){
        if(I)sum[I]=sum[I&(I-1)]+d[__builtin_ctz((unsigned)I)];
        if(sum[I]>20)continue;
        int outgoing=0,need=-1;bool bad=false;
        int covered[n]{};
        for(int i=0;i<n;i++){
            covered[i]=inc[i]&I;if(I>>i&1)covered[i]|=row[i];
            int left=cost[i]-__builtin_popcount((unsigned)covered[i]);
            if(left<0 || (left && (I>>i&1))){bad=true;break;}
            if(left){if(need>=0&&need!=left){bad=true;break;}need=left;outgoing|=1<<i;}
        }
        if(bad)continue;
        int t=__builtin_popcount((unsigned)outgoing);
        if(need>=0&&need!=t-1)continue;
        if(sum[I]+t*(t-1)/2!=20)continue;
        triedIn++;
        for(int i=0;i<n;i++)if(outgoing>>i&1)covered[i]|=outgoing^(1<<i);
        for(auto [i,j,k]:ordinary)
            if(!(covered[i]>>j&1)&&!(covered[i]>>k&1)&&!(covered[j]>>k&1)){bad=true;break;}
        if(bad)continue;
        grown++;
        int pos=0;string child;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            int len=n-1-j;child+=word.substr(pos,len);pos+=len;
            child+=(covered[i]>>j&1)?'0':'1';
        }
        cout<<child<<'\n';
    }
}

int main(int argc,char**argv){
    if(argc!=3)return 2;
    int n=atoi(argv[1]),limit=atoi(argv[2]);
    map<tuple<int,int,string>,uint64_t> counts;string word;uint64_t nodes=0,parents=0;
    while(cin>>word){Census c(n,limit,word,counts);c.search((1<<n)-1,0);nodes+=c.nodes;parents++;}
    for(auto const& [key,count]:counts){auto[e,h,p]=key;cerr<<e<<'\t'<<h<<'\t'<<p<<'\t'<<count<<'\n';}
    cerr<<"rows="<<testedRows<<" feasible_incoming="<<triedIn<<" grown="<<grown<<"\n";cerr<<"parents="<<parents<<" nodes="<<nodes<<" distinct_edge_shape_pairs="<<counts.size()<<'\n';
}
