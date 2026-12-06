// Restore one vertex to a fixed oriented ordinary parent when at most one new
// exceptional triple is affordable. A mask of requirements indexes the parent's ordinary triples.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using M=unsigned;
using W=uint64_t;
using TripleBits=array<W,5>;
static int const n=15, full=(1<<n)-1, target=334;
static int pop(M a){return static_cast<int>(std::popcount(a));}
static int first(M a){return std::countr_zero(a);}
static int choose2(int a){return a*(a-1)/2;}
static bool empty(TripleBits x){return !(x[0]|x[1]|x[2]|x[3]|x[4]);}
static TripleBits intersection(TripleBits a,TripleBits b){
    return {a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3],a[4]&b[4]};
}
static unsigned first_triple(TripleBits x){
    for(unsigned i=0;i<5;i++)if(x[i])return 64*i+std::countr_zero(x[i]);
    throw logic_error("no triangle");
}
struct Parent {
    string word;
    vector<array<int,3>> edges;
    array<int,n> cap{};
    array<array<TripleBits,n>,n> pairhits{};
    vector<TripleBits> no_out_pair;
    TripleBits all{};
    explicit Parent(string w):word(std::move(w)),no_out_pair(1<<n) {
        int position=0;array<int,n> degree{};
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++) {
            char c=word.at(position++); if(c=='0')continue;
            if(c!='1')throw invalid_argument("word");
            int e=edges.size();edges.push_back({i,j,k});W bit=W(1)<<(e%64);
            all[e/64]|=bit;
            pairhits[i][j][e/64]|=bit;pairhits[i][k][e/64]|=bit;pairhits[j][k][e/64]|=bit;
            degree[i]++;degree[j]++;degree[k]++;
        }
        if(position!=int(word.size())||(edges.size()!=274&&edges.size()!=275))throw invalid_argument("ordinary size");
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)pairhits[i][j]=pairhits[j][i];
        for(int i=0;i<n;i++)cap[i]=degree[i]+n-1-(target-int(edges.size()));
        no_out_pair[0]=all;
        for(M O=1;O<=full;O++){
            M prev=O&(O-1);int next=first(O);auto x=no_out_pair[prev];
            for(M m=prev;m;m&=m-1){
                const auto& hit=pairhits[next][first(m)];
                for(int b=0;b<5;b++)x[b]&=~hit[b];
            }
            no_out_pair[O]=x;
        }
    }
    string child(const array<M,n>& omitted)const {
        string out;int k=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            int l=n-1-j;out+=word.substr(k,l);k+=l;out+= (omitted[i]>>j&1)?'0':'1';
        }
        return out;
    }
};
struct Sweep {
    uint64_t rows=0, Ichoices=0, Ochoices=0, repairs=0, valid=0;
    set<string> accepted;
    void run(const Parent& p,const array<M,n>& r) {
        array<M,n> incoming{};array<int,n> size{};
        int old_forks=0,old_arcs=0;
        for(int i=0;i<n;i++){
            if(r[i]>full || (r[i]>>i&1))throw invalid_argument("arc mask");
            size[i]=pop(r[i]);old_arcs+=size[i];old_forks+=choose2(size[i]);
            for(M z=r[i];z;z&=z-1){
                int j=first(z); if(r[j]>>i&1)throw invalid_argument("opposite");
                incoming[j]|=1u<<i;
            }
        }
        int old_holes=455-int(p.edges.size())-old_forks;
        const int omitted_budget=105-(target-int(p.edges.size()));
        if(old_holes<30||old_holes>31)throw invalid_argument("wrong hole budget");
        const int margin=31-old_holes;
        TripleBits source[n]{};
        for(int e=0;e<int(p.edges.size());e++){
            auto v=p.edges[e];M m=(1u<<v[0])|(1u<<v[1])|(1u<<v[2]);
            for(int i:v){
                int degree=pop(m&r[i]);if(degree>1)throw invalid_argument("ordinary fork");
                if(degree)source[i][e/64]|=W(1)<<(e%64);
            }
        }
        rows++;
        vector<TripleBits> unh(1<<n);unh[0]=p.all;
        array<int,1<<n> sum{};
        for(M I=0;I<=full;I++) {
            if(I){
                int i=first(I);M prev=I&(I-1);sum[I]=sum[prev]+size[i];
                for(int b=0;b<5;b++)unh[I][b]=unh[prev][b]&~source[i][b];
            }
            if(sum[I]>omitted_budget)continue;
            for(int t=0;t<=10;t++) {
                int left=omitted_budget-sum[I]-choose2(t);
                if(left<0||left>margin||old_arcs+pop(I)+t<87||t>n-pop(I))continue;
                array<M,n> forced{};
                M eligible=0;bool bad=false;
                for(int i=0;i<n;i++){
                    forced[i]=(incoming[i]&I)|((I>>i&1)?r[i]:0u);
                    int slack=p.cap[i]-pop(forced[i]);if(slack<0){bad=true;break;}
                    if(!(I>>i&1)&&slack>=t-1)eligible|=1u<<i;
                }
                if(bad||pop(eligible)<t)continue;
                Ichoices++;
                for(M O=eligible;; O=(O-1)&eligible){
                    if(pop(O)==t){
                        Ochoices++;
                        auto unf=intersection(unh[I],p.no_out_pair[O]);
                        if(empty(unf)||left){
                            auto missing=forced;
                            for(M z=O;z;z&=z-1)missing[first(z)]|=O^(z&-z);
                            auto add=[&](int a,int b) {
                                if((missing[a]>>b&1)||pop(missing[a])>=p.cap[a]||pop(missing[b])>=p.cap[b])return;
                                const auto& hit=p.pairhits[a][b];
                                for(int w=0;w<5;w++)if(unf[w]&~hit[w])return;
                                missing[a]|=1u<<b;missing[b]|=1u<<a;
                                valid++;accepted.insert(p.child(missing));
                                missing[a]^=1u<<b;missing[b]^=1u<<a;
                            };
                            if(!left){valid++;accepted.insert(p.child(missing));}
                            else if(empty(unf)){
                                for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){repairs++;add(a,b);}
                            }else{
                                auto tr=p.edges[first_triple(unf)];
                                repairs+=3;add(tr[0],tr[1]);add(tr[1],tr[2]);add(tr[0],tr[2]);
                            }
                        }
                    }
                    if(!O)break;
                }
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    ifstream seeds(argv[1]),orient(argv[2]);ofstream out(argv[3]);string l;vector<string> words;
    while(getline(seeds,l))words.push_back(l);
    int previous=-1;unique_ptr<Parent> p;Sweep s;
    while(getline(orient,l)){
        istringstream input(l);int id;input>>id;if(!input)throw invalid_argument("id");
        if(id!=previous){p=make_unique<Parent>(words.at(id));previous=id;}
        array<M,n> r{};for(auto& x:r){input>>x;if(!input)throw invalid_argument("row");}
        s.run(*p,r);
    }
    for(const auto& w:s.accepted)out<<w<<'\n';
    cout<<"rows="<<s.rows<<" incoming="<<s.Ichoices<<" outgoing="<<s.Ochoices
        <<" repairs="<<s.repairs<<" valid="<<s.valid<<" distinct_words="<<s.accepted.size()<<'\n';
}
