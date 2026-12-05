#define main block_solver_entry
#include "block_solver.cpp"
#undef main

#include <random>
bool by_definition(const vector<int>& X, int k) {
    if (k==int(primes.size())) {
        vector<int> counts(block_count);
        for (int i:X) ++counts[block_id[i]];
        int deficit=0;
        for(int count:counts) deficit+=max(0,count-block_cap);
        return deficit<=global_cap;
    }
    for(int r=0;r<primes[k];++r) {
        vector<int> Y;
        for(int i:X) if(residues[k][i]!=r)Y.push_back(i);
        if(by_definition(Y,k+1))return true;
    }
    return false;
}
int main() {
    mt19937 gen(47);
    int yes=0,no=0;
    for(int a=0;a<900;++a) {
        int n=8+gen()%32, m=1+gen()%4;
        block_count=1+gen()%5;
        block_id.resize(n);
        for(int& x:block_id)x=gen()%block_count;
        primes={3,5,7,11};primes.resize(m);
        residues.assign(m,Row(n));
        for(int k=0;k<m;++k) for(auto& v:residues[k])v=gen()%primes[k];
        vector<int> X(n),P(m);iota(X.begin(),X.end(),0);iota(P.begin(),P.end(),0);
        for(int local:{0,2,4})for(int cap:{0,2,5}) {
            block_cap=local;global_cap=cap;
            bool found=search(X,P,0);
            if(found!=by_definition(X,0))return 1;
            if(found)yes++;else no++;
        }
    }
    cout<<"cases="<<yes+no<<" feasible="<<yes<<" infeasible="<<no<<'\n';
}
