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

static uint64_t orientations=0,incomingGood=0,outgoingGood=0,positive=0;
static void grow(const string&,const vector<int>&,const vector<array<int,3>>&);
struct Census {
    string original;
    int n, limit, edges, required, ordinaryCount;
    vector<array<int,3>> triples;
    vector<bool> ordinary;
    vector<vector<pair<int,int>>> domains;
    vector<vector<int>> maximum;
    vector<int> rows, allowed;
    map<tuple<int,int,string>,uint64_t>& counts;
    uint64_t nodes=0;
    Census(int n_,int h,const string& word,map<tuple<int,int,string>,uint64_t>& c):
        original(word),n(n_),limit(h),counts(c) {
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
        grow(original,rows,holes);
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

static int childEdges,childH,requestedOldH;
static void grow(const string& w,const vector<int>& rows,const vector<array<int,3>>& holes){
    const int n=rows.size(),target=childEdges,full=(1<<n)-1;
    const int caps10[]={67,69,70,72,74,74};
    const int caps11[]={92,94,95,96,98,100};
    const int *caps=n==10?caps10:caps11;
    int added=childH-int(holes.size());
    if(int(holes.size())!=requestedOldH||added<0||added>1)return;
    ++orientations;
    vector<array<int,3>> triples;
    int incoming[12]{},oldHD[12]{},ordinaryDegree[12]{},d[12]{};
    int e=count(w.begin(),w.end(),'1'),want=target-e,omissions=n*(n-1)/2-want;
    int at=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++)if(w[at]=='1'){
        ordinaryDegree[i]++;ordinaryDegree[j]++;ordinaryDegree[k]++;triples.push_back({i,j,k});}
    for(auto t:holes)for(int i:t)oldHD[i]++;
    for(int i=0;i<n;i++){
        d[i]=__builtin_popcount((unsigned)rows[i]);
        for(int j=0;j<n;j++)if(rows[i]>>j&1)incoming[j]|=1<<i;
    }
    vector<pair<int,int>> candidates;
    if(!added)candidates.push_back({-1,-1});
    else for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)candidates.push_back({a,b});
    for(auto [a,b]:candidates){
    int boundsum=e,lo[12]{},hi[12]{},bound[12]{};
    for(int i=0;i<n;i++){
        int hh=oldHD[i]+(i==a||i==b);
        bound[i]=min(e,caps[childH-hh]);boundsum+=bound[i];
    }
    const int slack=boundsum-(n-2)*target;
    if(slack<0)continue;
    bool okay=true;
    for(int i=0;i<n;i++){
        hi[i]=n-1-target+ordinaryDegree[i]+bound[i];lo[i]=max(0,hi[i]-slack);
        if(hi[i]<0)okay=false;
    }
    if(!okay)continue;
    int weight[1<<11]{};
    for(int I=0;I<=full;I++){
        if(I)weight[I]=weight[I&(I-1)]+d[__builtin_ctz((unsigned)I)];
        const int extra=omissions-added-weight[I];if(extra<0)continue;
        int t=0;while(t*(t-1)/2<extra)t++;
        if(t*(t-1)/2!=extra||t>n-__builtin_popcount((unsigned)I))continue;
        int missing[12]{},required=0,allowed=0;bool bad=false;
        for(int i=0;i<n;i++){
            missing[i]=(incoming[i]&I)|((I>>i&1)?rows[i]:0);
            if(added&&i==a&&(missing[i]>>b&1)){bad=true;break;}
            if(added&&(i==a||i==b))missing[i]|=1<<(i==a?b:a);
            int already=__builtin_popcount((unsigned)missing[i]);
            bool bare=lo[i]<=already&&already<=hi[i];
            bool extended=t>=2&&!(I>>i&1)&&lo[i]<=already+t-1&&already+t-1<=hi[i];
            if(!bare&&!extended){bad=true;break;}
            if(!bare)required|=1<<i;
            if(extended)allowed|=1<<i;
        }
        if(bad||__builtin_popcount((unsigned)required)>t||__builtin_popcount((unsigned)allowed)<t)continue;
        incomingGood++;
        int free=allowed^required;
        for(int k=free;;k=(k-1)&free){
            int O=required|k;
            if(__builtin_popcount((unsigned)O)==t&&(!added||!(O>>a&1)||!(O>>b&1))){
                ++outgoingGood;
                bool ok=true;
                for(auto [a,b,c]:triples){
                    if((missing[a]>>b&1)||(missing[a]>>c&1)||(missing[b]>>c&1))continue;
                    if(__builtin_popcount((unsigned)(O&((1<<a)|(1<<b)|(1<<c))))<2){ok=false;break;}
                }
                if(ok){
                    ++positive;
                    string child;int pos=0;
                    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
                        int len=n-1-j;child+=w.substr(pos,len);pos+=len;
                        bool denied=(missing[i]>>j&1)||((O>>i&1)&&(O>>j&1));
                        child+=denied?'0':'1';
                    }
                    cout<<child<<'\n';
                }
            }
            if(!k)break;
        }
    }
}
}

int main(int argc,char**argv){
    if(argc!=5)return 2;childEdges=atoi(argv[3]);childH=atoi(argv[4]);requestedOldH=atoi(argv[2]);
    int n=atoi(argv[1]),limit=atoi(argv[2]);
    map<tuple<int,int,string>,uint64_t> counts;string word;uint64_t nodes=0,parents=0;
    while(cin>>word){Census c(n,limit,word,counts);c.search((1<<n)-1,0);nodes+=c.nodes;parents++;}
    for(auto const& [key,count]:counts){auto[e,h,p]=key;cout<<e<<'\t'<<h<<'\t'<<p<<'\t'<<count<<'\n';}
    cerr<<"orientations="<<orientations<<" incoming="<<incomingGood<<" outgoing="<<outgoingGood<<" positives="<<positive<<"\n";cerr<<"parents="<<parents<<" nodes="<<nodes<<" distinct_edge_shape_pairs="<<counts.size()<<'\n';
}
