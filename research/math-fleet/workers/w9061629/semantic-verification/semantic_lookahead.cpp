// One-level failed-literal tests within each fixed registered sign word.
// Use exactly the same direct local clauses as the unbranched certificates.
#define main semantic_closure_driver
#include "semantic_closure.cpp"
#undef main
#include <string>

struct Model {
    const Theory& t;
    array<int,4097> value{};
    vector<int> trail;

    void set(int l) { value[abs(l)]=l; trail.push_back(l); }
    void back(size_t mark) {
        while (trail.size()>mark) {value[abs(trail.back())]=0;trail.pop_back();}
    }
    bool propagate(size_t start) {
        for (size_t i=start;i<trail.size();i++) {
            for (int row:t.uses[key(-trail[i])]) {
                int u=0;
                bool complete=false;
                for (int l:t.clauses[row]) if (l) {
                    if (value[abs(l)]==l) {complete=true;break;}
                    if (!value[abs(l)]) {
                        if (u) {complete=true;break;}
                        u=l;
                    }
                }
                if (complete) continue;
                if (!u) return false;
                set(u);
            }
        }
        return true;
    }
    bool assume(int l) {
        size_t start=trail.size();
        set(l);
        return propagate(start);
    }
};

int main(int argc,char** argv) {
    int start=argc>1?stoi(argv[1]):0,end=argc>2?stoi(argv[2]):990;
    Theory t=theory(3);
    vector<int> candidates;
    for (int gap=2;gap<16;gap++) for (int b=1;b<16;b++) for (int a=0;a<b;a++) {
        int c=a+gap;
        if (b<c && c<16) candidates.push_back(triple(a,b,c));
    }
    int idx=-1,unbranched=0,failed=0,rest=0;
    cout<<"index,word,depth,failedLiterals,totalAssigned,probes\n";
    for (unsigned w=0;w<16384;w++) if (allowed(w)) {
        ++idx;
        if (idx<start || idx>=end) continue;
        Model s{t,{},{}};
        for (int i=0;i<14;i++) s.set(((w>>i)&1?1:-1)*triple(i,i+1,i+2));
        s.set(triple(6,7,9));s.set(-triple(6,8,9));
        bool ok=s.propagate(0);
        int nfailed=0,probes=0;
        int mode=0;
        if (!ok) unbranched++;
        else {
            for (;;) {
                int previous=nfailed;
                for (int v:candidates) {
                    if (s.value[v]) continue;
                    size_t mark=s.trail.size();
                    for (int l:{v,-v}) {
                        ++probes;
                        ok=s.assume(l);
                        s.back(mark);
                        if (!ok) {
                            ++nfailed;
                            ok=s.assume(-l);
                            break;
                        }
                    }
                    if (!ok) break;
                }
                if (!ok || nfailed==previous) break;
            }
            if (!ok) {mode=1;failed++;}
            else {mode=2;rest++;}
        }
        cout<<idx<<','<<w<<','<<mode<<','<<nfailed<<','<<s.trail.size()<<','<<probes<<'\n';
        if (idx%25==0) cout.flush();
    }
    cerr<<unbranched<<" direct, "<<failed<<" after failed-literal closure, "<<rest<<" surviving\n";
    return 0;
}
