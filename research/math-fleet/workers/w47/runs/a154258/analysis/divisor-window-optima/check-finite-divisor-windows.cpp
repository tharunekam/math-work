#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

bool finish_cover(const vector<int>& points, int slots, const vector<vector<int>>& factors, vector<int>& answer) {
    if (points.empty()) return true;
    if (!slots) return false;
    int chosen=*min_element(points.begin(),points.end(),[&](int a,int b){return factors[a].size()<factors[b].size();});
    for (int q:factors[chosen]) {
        vector<int> remaining;
        for (int x:points) if (x%q) remaining.push_back(x);
        answer.push_back(q);
        if (finish_cover(remaining,slots-1,factors,answer)) return true;
        answer.pop_back();
    }
    return false;
}

int main() {
    int m,parity,bound;
    if (!(cin>>m>>parity>>bound) || m<0 || bound<1 || (parity!=0 && parity!=1)) return 1;
    vector<int> shifts;
    for (int h;cin>>h;) shifts.push_back(h);
    if(shifts.empty() || shifts.back()!=bound || !is_sorted(shifts.begin(),shifts.end()))return 2;
    vector<vector<int>> factors(bound+3);
    for (int p=2;p<=bound+2;++p) if (factors[p].empty()) {
        for(int n=p;n<=bound+2;n+=p) factors[n].push_back(p);
    }
    for(int n=parity;n<=bound+2;n+=2) {
        vector<int> points,forced;
        for(int h:shifts) {
            if(h+3>n)break;
            int v=n-h;
            points.push_back(v);
            if (factors[v].size()==1 && factors[v][0]==v) forced.push_back(v);
            if(int(forced.size())>m)break;
        }
        if(int(forced.size())>m)continue;
        vector<int> remaining;
        for(int v:points) {
            bool hit=any_of(forced.begin(),forced.end(),[&](int q){return v%q==0;});
            if(!hit)remaining.push_back(v);
        }
        int slots=m-int(forced.size());
        if(finish_cover(remaining,slots,factors,forced)) {
            if (!all_of(points.begin(),points.end(),[&](int v){
                return any_of(forced.begin(),forced.end(),[&](int q){return v%q==0;});
            }))return 3;
            cout<<n;
            for(int q:forced)cout<<" "<<q;
            cout<<"\n";
        }
    }
}
