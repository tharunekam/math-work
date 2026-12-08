// Unit closure on direct consequences of the six fields of E107ReachBridge.Laws.
// A signed triple is positive when its orientation has value true.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using Clause = array<int,4>;
using Label = array<int,8>;

static int triple(int a, int b, int c) { return 1 + 256*a + 16*b + c; }
static int key(int literal) { return 2*abs(literal) + (literal<0); }

struct Theory {
    vector<Clause> clauses;
    vector<Label> labels;
    array<vector<int>,8194> uses;

    void add(Clause clause, Label label) {
        for (int x : clause) for (int y : clause) if (x && x == -y) return;
        int index = clauses.size();
        clauses.push_back(clause);
        labels.push_back(label);
        for (int x : clause) if (x) uses[key(x)].push_back(index);
    }
};

static Theory theory(int stage) {
    Theory t;
    for (int mask=0;mask<65536;mask++) {
        int len=popcount(unsigned(mask));
        if (len<4 || len>6) continue;
        array<int,6> p{};
        int k=0;
        for (int a=0;a<16;a++) if (mask&(1<<a)) p[k++]=a;
        auto v=[&](int a,int b,int c){return triple(p[a],p[b],p[c]);};
        if (len==5) {
            t.add({-v(0,1,2),-v(1,2,3),-v(2,3,4),0},{0,p[0],p[1],p[2],p[3],p[4]});
            if (stage>=2) for (int b=p[0]+1;b<p[4];b++)
                t.add({-triple(p[0],b,p[4]),v(0,1,2),v(1,2,3),v(2,3,4)},
                      {2,p[0],p[1],p[2],p[3],p[4],b});
        }
        if (len==6) t.add({v(0,1,2),v(1,2,3),v(2,3,4),v(3,4,5)},
                          {1,p[0],p[1],p[2],p[3],p[4],p[5]});
        if (len==4 && stage>=1) {
            array<int,4> a{v(0,1,2),v(0,1,3),v(0,2,3),v(1,2,3)};
            for (int i=0;i<4;i++) for (int sign : {-1,1}) {
                Clause c{};
                int count=0;
                for (int j=0;j<4;j++) if (i!=j) {
                    c[count]=a[j]*sign*(count==1?-1:1);
                    ++count;
                }
                t.add(c,{3,p[0],p[1],p[2],p[3],i,sign});
            }
            if (stage>=3) for (int d=p[0]+1;d<p[3];d++)
                for (int e=d+1;e<p[3];e++)
                    t.add({-v(0,1,2),-v(1,2,3),triple(p[0],d,e),triple(d,e,p[3])},
                          {4,p[0],p[1],p[2],p[3],d,e});
        }
    }
    return t;
}

struct Result {
    bool conflict=false;
    int assigned=0;
    int coreClauses=0;
};

static Result close(const Theory& t, int word, ostream* trace, int index) {
    array<int,4097> truth{}, reason{};
    vector<int> trail;
    auto assign=[&](int literal,int why) {
        int v=abs(literal);
        truth[v]=literal;
        reason[v]=why;
        trail.push_back(literal);
    };
    for (int a=0;a<14;a++)
        assign(((word&(1<<a))?1:-1)*triple(a,a+1,a+2),-1);
    assign(triple(6,7,9),-1);
    assign(-triple(6,8,9),-1);
    int conflict=-1;
    for (size_t i=0;i<trail.size() && conflict<0;i++) {
        for (int row : t.uses[key(-trail[i])]) {
            int missing=0;
            bool satisfied=false;
            for (int l : t.clauses[row]) if (l) {
                if (truth[abs(l)]==l) { satisfied=true; break; }
                if (!truth[abs(l)]) {
                    if (missing) { satisfied=true; break; }
                    missing=l;
                }
            }
            if (satisfied) continue;
            if (!missing) { conflict=row; break; }
            assign(missing,row);
        }
    }
    int parents=0;
    if (conflict>=0) {
        vector<pair<int,int>> reasons;
        array<bool,4097> needed{};
        for (int l : t.clauses[conflict]) if (l) needed[abs(l)]=true;
        for (auto it=trail.rbegin();it!=trail.rend();++it) if (needed[abs(*it)]) {
            int why=reason[abs(*it)];
            if (why<0) continue;
            ++parents;
            reasons.emplace_back(*it,why);
            for (int l : t.clauses[why]) if (l && l!=*it) needed[abs(l)]=true;
        }
        ++parents;
        if (trace) {
            *trace<<"case "<<index<<" "<<word<<'\n';
            reverse(reasons.begin(),reasons.end());
            reasons.emplace_back(0,conflict);
            for (auto [lit,row] : reasons) {
                *trace<<lit;
                for (int p : t.labels[row]) *trace<<' '<<p;
                for (int p : t.clauses[row]) *trace<<' '<<p;
                *trace<<'\n';
            }
        }
    }
    return {conflict>=0,int(trail.size()),parents};
}

static bool allowed(unsigned word) {
    if (((word>>6)&3)!=1) return false;
    if (word&(word>>1)&(word>>2)) return false;
    unsigned neg=(~word)&16383;
    return !(neg&(neg>>1)&(neg>>2)&(neg>>3));
}

int main(int argc,char** argv) {
    ofstream trace;
    if (argc==2) trace.open(argv[1]);
    cout<<"stage,index,word,conflict,assigned,coreClauses\n";
    for (int stage=0;stage<=3;stage++) {
        auto t=theory(stage);
        int closed=0,total=0,parents=0;
        for (unsigned w=0;w<(1<<14);w++) if (allowed(w)) {
            const auto r=close(t,w,stage==3 && argc==2?&trace:nullptr,total);
            cout<<stage<<','<<total++<<','<<w<<','<<r.conflict<<','<<r.assigned<<','<<r.coreClauses<<'\n';
            closed+=r.conflict;
            parents+=r.coreClauses;
        }
        cerr<<"stage "<<stage<<": "<<t.clauses.size()<<" clauses, "<<closed<<" / "<<total
            <<" conflicts, "<<parents<<" semantic clauses in projected cores\n";
    }
    return 0;
}
