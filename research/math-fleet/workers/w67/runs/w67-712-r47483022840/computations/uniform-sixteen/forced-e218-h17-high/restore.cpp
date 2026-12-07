// Restore one vertex to a fixed oriented ordinary parent when at most two new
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
using TripleBits=array<W,3>;
static int const n=13, full=(1<<n)-1, target=218;
static int pop(M a){return static_cast<int>(std::popcount(a));}
static int first(M a){return std::countr_zero(a);}
static int choose2(int a){return a*(a-1)/2;}
static bool empty(TripleBits x){return !(x[0]|x[1]|x[2]);}
static TripleBits intersection(TripleBits a,TripleBits b){
    return {a[0]&b[0],a[1]&b[1],a[2]&b[2]};
}
static unsigned first_triple(TripleBits x){
    for(unsigned i=0;i<3;i++)if(x[i])return 64*i+std::countr_zero(x[i]);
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
        if(position!=int(word.size())||edges.size()!=173)throw invalid_argument("ordinary size");
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)pairhits[i][j]=pairhits[j][i];
        for(int i=0;i<n;i++)cap[i]=degree[i]+n-1-(target-173);
        no_out_pair[0]=all;
        for(M O=1;O<=full;O++){
            M prev=O&(O-1);int next=first(O);auto x=no_out_pair[prev];
            for(M m=prev;m;m&=m-1){
                const auto& hit=pairhits[next][first(m)];
                for(int b=0;b<3;b++)x[b]&=~hit[b];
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
        int old_holes=286-173-old_forks;
        if(old_holes<15||old_holes>17)throw invalid_argument("wrong hole budget");
        const int margin=17-old_holes;
        auto cap=p.cap;
        int pos=0,degree[n]{};
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,pos++){
            if(p.word[pos]=='1')continue;
            if((r[i]>>j&1)&&(r[i]>>k&1))continue;
            if((r[j]>>i&1)&&(r[j]>>k&1))continue;
            if((r[k]>>i&1)&&(r[k]>>j&1))continue;
            degree[i]++;degree[j]++;degree[k]++;
        }
        const int upper13[18]={158,160,162,164,165,166,167,168,169,170,171,171,171,171,171,173,173,173};
        for(int i=0;i<n;i++)cap[i]-=173-upper13[17-degree[i]];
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
                for(int b=0;b<3;b++)unh[I][b]=unh[prev][b]&~source[i][b];
            }
            if(sum[I]>33)continue;
            for(int t=0;t<=8;t++) {
                int left=33-sum[I]-choose2(t);
                if(left<0||left>margin||old_arcs+pop(I)+t<61||t>n-pop(I))continue;
                array<M,n> forced{};
                M eligible=0;bool bad=false;
                for(int i=0;i<n;i++){
                    forced[i]=(incoming[i]&I)|((I>>i&1)?r[i]:0u);
                    int slack=cap[i]-pop(forced[i]);if(slack<0){bad=true;break;}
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
                            auto repair=[&](auto&& self,TripleBits pending,int remaining)->void{
                                if(!remaining){
                                    if(empty(pending)){valid++;accepted.insert(p.child(missing));}
                                    return;
                                }
                                // Every new omitted pair must be necessary for an ordinary parent
                                // triangle in a saturated E218 graph. H17 with at least 61 arcs
                                // has no augmentable ordinary E218 representative.
                                if(empty(pending))return;
                                auto tr=p.edges[first_triple(pending)];
                                for(int k=0;k<3;k++){
                                    int a=tr[k],b=tr[(k+1)%3];repairs++;
                                    if((missing[a]>>b&1)||pop(missing[a])>=cap[a]||pop(missing[b])>=cap[b])continue;
                                    TripleBits next=pending;
                                    for(int z=0;z<3;z++)next[z]&=~p.pairhits[a][b][z];
                                    if(remaining==1&&!empty(next))continue;
                                    missing[a]|=1u<<b;missing[b]|=1u<<a;
                                    self(self,next,remaining-1);
                                    missing[a]^=1u<<b;missing[b]^=1u<<a;
                                }
                            };
                            repair(repair,unf,left);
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
