#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
int p, delta;
vector<vector<U>> forb;
U sq, splitmask;
int best, mixed, bestMass, mixedMass;
U bw, mw;
uint64_t nodes;
vector<int> mass;

int mod(int x) { x %= p; return x < 0 ? x+p : x; }
int inv(int a) { for (int b=1;b<p;b++) if (a*b%p==1) return b; abort(); }
U bit(int a) { return U(1)<<mod(a); }
void edge(U e) {
    for(U t=e;t;t&=t-1) { int x=__builtin_ctzll(t); forb[x].push_back(e^bit(x)); }
}
bool can(U s,int x) {
    for(U e:forb[x]) if((s&e)==e) return false;
    return true;
}
void dfs(U s,U cand,int value) {
    ++nodes;
    int n=__builtin_popcountll(s);
    if(n>best || (n==best && value>bestMass)) { best=n; bestMass=value; bw=s; }
    if((s&splitmask) && (n>mixed || (n==mixed && value>mixedMass))) {
        mixed=n; mixedMass=value; mw=s;
    }
    if(n+__builtin_popcountll(cand)<min(best,mixed)) return;
    while(cand) {
        int x=__builtin_ctzll(cand); U b=bit(x); cand^=b;
        if(n+1+__builtin_popcountll(cand)<min(best,mixed)) break;
        U ss=s|b,cc=0;
        for(U t=cand;t;t&=t-1) { int y=__builtin_ctzll(t); if(can(ss,y)) cc|=bit(y); }
        dfs(ss,cc,value+mass[x]);
    }
}
string json_list(U s) {
    string z="[";
    for(int i=0;i<p;i++) if(s&bit(i)) { if(z.size()>1) z+=","; z+=to_string(i); }
    return z+"]";
}
int main(int argc,char**argv) {
    int upper=argc>1?atoi(argv[1]):61;
    if(upper>61 || upper<7) return 2;
    for(p=7;p<=upper;p++) {
        bool prime=true;
        for(int x=2;x*x<=p;x++) if(p%x==0) prime=false;
        if(!prime) continue;
        sq=0; for(int i=0;i<p;i++) sq|=bit(i*i);
        int ns=2; while(sq&bit(ns)) ++ns;
        for(int de:{1,ns}) {
            delta=de; splitmask=0; mass.assign(p,0);
            for(int t=0;t<p;t++) {
                int disc=mod(t*t-4*delta);
                bool split=(sq&bit(disc))!=0;
                if(split) splitmask|=bit(t);
                mass[t]=p*(p+(disc==0?0:split?1:-1));
            }
            forb.assign(p,{}); set<U> edges;
            for(int c=1;c<p;c++) {
                int sig=mod(c+delta*inv(c));
                for(int a=0;a<p;a++) {
                    edges.insert(bit(a)|bit(a+c)|bit(a+2*c));
                    edges.insert(bit(a)|bit(a+c)|bit(a+3*c)|bit(a+4*c));
                    edges.insert(bit(a)|bit(a+c)|bit(sig));
                }
            }
            for(U e:edges) edge(e);
            best=mixed=bestMass=mixedMass=-1; bw=mw=0; nodes=0;
            dfs(0,(U(1)<<p)-1,0);
            cout<<"{\"p\":"<<p<<",\"delta\":"<<delta<<",\"optimum\":"<<best
                <<",\"witness\":"<<json_list(bw)<<",\"mass\":"<<bestMass
                <<",\"mixed_optimum\":"<<mixed<<",\"mixed_witness\":"<<json_list(mw)
                <<",\"mixed_mass\":"<<mixedMass<<",\"edges\":"<<edges.size()
                <<",\"nodes\":"<<nodes<<"}"<<endl;
        }
    }
}
