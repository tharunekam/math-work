// Build or replay sparse individualization hints. Input: the fixed eighteen-byte layer files.
// Every permitted augmentation passes a bijection check and literal image membership test.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Row = array<unsigned char,18>;
using Trio = array<int,3>;
using Perm = array<int,11>;
using Group = vector<int>;
array<Trio,165> triples;
array<uint64_t,165> pairs;
array<int,2048> ids;

void init() {
    int p=0,e[11][11]={};
    for(int a=0;a<11;a++) for(int b=a+1;b<11;b++) e[a][b]=p++;
    int t=0;
    for(int a=0;a<11;a++) for(int b=a+1;b<11;b++) for(int c=b+1;c<11;c++) {
        triples[t]={a,b,c};
        pairs[t]=(1ULL<<e[a][b])|(1ULL<<e[a][c])|(1ULL<<e[b][c]);
        ids[(1<<a)|(1<<b)|(1<<c)]=t++;
    }
}
vector<Row> readRows(string filename) {
    ifstream f(filename,ios::binary);
    if(!f) throw runtime_error("missing "+filename);
    vector<Row> out; Row r;
    while(f.read(reinterpret_cast<char*>(r.data()),r.size())) out.push_back(r);
    if(f.gcount()!=0 || !is_sorted(out.begin(),out.end())) throw runtime_error("invalid layer");
    return out;
}
struct Refine {
    array<vector<pair<int,int>>,11> links;
    bitset<165> present;
    Refine(Row s,int d) {
        for(int i=0;i<d;i++) {
            auto v=triples.at(s[i]); present.set(s[i]);
            for(int j=0;j<3;j++) links[v[j]].emplace_back(v[(j+1)%3],v[(j+2)%3]);
        }
    }
    uint64_t sig(int v,const Perm& color) const {
        vector<int> a;
        for(auto [x,y]:links[v]) {
            int l=color[x],r=color[y];a.push_back(min(l,r)*11+max(l,r));
        }
        sort(a.begin(),a.end());
        uint64_t s=color[v]*6+a.size();
        for(auto t:a)s=s*128+t;
        for(size_t t=a.size();t<5;t++)s*=128;
        return s;
    }
    bool twins(int u,int v) const {
        if(links[u].size()!=links[v].size())return false;
        for(auto [a,b]:links[u])if(a!=v && b!=v && !present[ids[(1<<v)|(1<<a)|(1<<b)]])return false;
        return true;
    }
    bool guided(unsigned hint,Perm& result) const {
        Perm c{};int classes=1;
        for(int depth=0;depth<12;depth++) {
            vector<Group> groups;
            for(;;) {
                map<uint64_t,Group> keyed;
                for(int i=0;i<11;i++)keyed[sig(i,c)].push_back(i);
                groups.clear();for(auto&x:keyed)groups.push_back(x.second);
                for(int j=0;j<(int)groups.size();j++)for(int i:groups[j])c[i]=j;
                if((int)groups.size()==classes)break;
                classes=groups.size();
            }
            Group split;
            for(auto&g:groups)if((split.empty() || g.size()<split.size()) &&
                any_of(g.begin(),g.end(),[&](int x){return !twins(g.front(),x);}))split=g;
            if(split.empty()){
                int k=0;for(auto&g:groups)for(int x:g)result[x]=k++;
                return k==11;
            }
            if(hint%11>=split.size())return false;
            c[split[hint%11]]=classes++;hint/=11;
        }
        return false;
    }
};
bool verifyImage(const vector<Row>& next,const Row& s,int d,const Perm& p) {
    auto q=p;sort(q.begin(),q.end());
    for(int i=0;i<11;i++)if(q[i]!=i)return false;
    Row child{};
    for(int j=0;j<d;j++) {
        auto [a,b,c]=triples.at(s[j]);
        child[j]=ids[(1<<p[a])|(1<<p[b])|(1<<p[c])];
    }
    sort(child.begin(),child.begin()+d);
    return binary_search(next.begin(),next.end(),child);
}
unsigned readHint(istream& f) {
    unsigned x=0;
    for(int shift=0;shift<28;shift+=7){
        int ch=f.get();if(ch<0)throw runtime_error("truncated hint");
        x|=unsigned(ch&127)<<shift;if(ch<128)return x;
    }
    throw runtime_error("too wide hint");
}
void writeHint(ostream& f,unsigned x) {
    while(x>=128){f.put((x&127)|128);x>>=7;}f.put(x);
}
int main(int argc,char**argv) {
    if(argc!=3){cerr<<"usage: compact data generate|verify\n";return 2;}
    const string dir=argv[1],mode=argv[2];
    if(mode!="generate" && mode!="verify")return 2;
    init();uint64_t states=0,arcs=0,nonzero=0;
    for(int d=0;d<18;d++) {
        const auto layer=readRows(dir+"/layer-"+to_string(d)+".bin");
        if(!d && (layer.size()!=1 || layer[0]!=Row{}))throw runtime_error("missing root");
        vector<Row> next;if(d<17)next=readRows(dir+"/layer-"+to_string(d+1)+".bin");
        string hp=dir+"/hint-"+to_string(d)+".bin";
        ifstream input;ofstream output;
        if(mode=="generate")output.open(hp,ios::binary);else input.open(hp,ios::binary);
        uint64_t steps=0;
        for(Row r:layer) {
            uint64_t used=0;
            for(int i=0;i<d;i++) {
                if(used & pairs.at(r[i]))throw runtime_error("invalid source pairs");
                used|=pairs.at(r[i]);
            }
            for(int t=0;t<165;t++)if(!(used & pairs[t])) {
                if(d==17)throw runtime_error("top layer extendible");
                r[d]=t;Refine ref(r,d+1);Perm p;
                unsigned h=0;
                if(mode=="generate"){
                    for(;h<1024;h++)if(ref.guided(h,p) && verifyImage(next,r,d+1,p))break;
                    if(h==1024)throw runtime_error("no hint through 1023");
                    writeHint(output,h);
                }else{
                    h=readHint(input);
                    if(!ref.guided(h,p) || !verifyImage(next,r,d+1,p))throw runtime_error("bad image");
                }
                nonzero+=h!=0;++steps;
            }
        }
        if(mode=="verify" && input.get()!=-1)throw runtime_error("trailing hints");
        states+=layer.size();arcs+=steps;cout<<d<<" "<<layer.size()<<" "<<steps<<endl;
    }
    cout<<"states "<<states<<" transitions "<<arcs<<" nonzero_hints "<<nonzero<<endl;
}
