// Exhaustive unit-two-minor lattice basis certificate, sizes 1 through 5.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Row = array<int,5>;
using Mat = array<Row,5>;
int n;
vector<Row> rows;
vector<vector<int>> adj;
vector<int> chosen;
array<long long,100> counts, outside_tests;
array<int,100> min2, min3;

int det(Mat a, int k) {
    if (!k) return 1;
    int prev=1, sign=1;
    for (int i=0; i<k-1; ++i) {
        int p=i;
        while (p<k && !a[p][i]) ++p;
        if (p==k) return 0;
        if (p!=i) { swap(a[p],a[i]); sign=-sign; }
        int pivot=a[i][i];
        for (int j=i+1; j<k; ++j)
            for (int l=i+1; l<k; ++l) {
                int z=a[j][l]*pivot-a[j][i]*a[i][l];
                assert(z%prev==0);
                a[j][l]=z/prev;
            }
        prev=pivot;
    }
    return sign*a[k-1][k-1];
}
Mat minor_matrix(const Mat& a, int k, int i, int j) {
    Mat b{};
    int r=0;
    for (int x=0; x<k; ++x) if (x!=i) {
        int c=0;
        for (int y=0; y<k; ++y) if (y!=j) b[r][c++]=a[x][y];
        ++r;
    }
    return b;
}
// Independent signed-permutation expansion by rows, with no pivot division.
int det_expand(const Mat& a, int k, int row=0, int used=0) {
    if (row==k) return 1;
    int sign=1, sum=0;
    for (int j=0; j<k; ++j) if (!(used&(1<<j))) {
        if (a[row][j]) sum+=sign*a[row][j]*det_expand(a,k,row+1,used|(1<<j));
        sign=-sign;
    }
    return sum;
}
int rankp(Mat a,int p) {
    int r=0;
    for (int j=0;j<n;++j) {
        int k=r;
        while (k<n && a[k][j]%p==0) ++k;
        if (k==n) continue;
        swap(a[r],a[k]);
        int pivot=a[r][j]%p;
        for (int i=r+1;i<n;++i) {
            int b=a[i][j]%p;
            for (int t=j;t<n;++t) a[i][t]=(pivot*a[i][t]-b*a[r][t])%p;
        }
        ++r;
    }
    return r;
}
bool compatible(const Row& a,const Row& b) {
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
        if(abs(a[i]*b[j]-a[j]*b[i])>1) return false;
    return true;
}
void inspect() {
    Mat a{}, cof{};
    for(int i=0;i<n;++i) a[i]=rows[chosen[i]];
    int signed_d=det(a,n);
    assert(signed_d==det_expand(a,n));
    int d=abs(signed_d);
    assert(d<100);
    ++counts[d];
    if(d) {
        min2[d]=min(min2[d],rankp(a,2));
        min3[d]=min(min3[d],rankp(a,3));
    }
    if(d<=1) return;
    vector<Row> columns(n);
    for(int j=0;j<n;++j) for(int i=0;i<n;++i) {
        columns[j][i]=a[i][j];
        cof[i][j]=((i+j)%2?-1:1)*det(minor_matrix(a,n,i,j),n-1);
    }
    // A candidate column and its negative give identical divisibility and size tests.
    for(const Row& v: rows) {
        bool ok=true;
        for(const Row& c:columns) if(!compatible(c,v)) {ok=false;break;}
        if(!ok) continue;
        bool outside=false, smaller=false;
        for(int j=0;j<n;++j) {
            int z=0;
            for(int i=0;i<n;++i) z+=cof[i][j]*v[i];
            if(z%d) outside=true;
            if(z && abs(z)<d) smaller=true;
        }
        if(outside) {
            ++outside_tests[d];
            assert(smaller);
        }
    }
}
void visit(const vector<int>& candidates) {
    if((int)chosen.size()==n) {inspect();return;}
    for(int q=0;q<(int)candidates.size();++q) {
        if((int)candidates.size()-q<n-(int)chosen.size()) break;
        int i=candidates[q];
        vector<int> sub;
        for(int j=q+1;j<(int)candidates.size();++j)
            if(adj[i][candidates[j]]) sub.push_back(candidates[j]);
        chosen.push_back(i); visit(sub); chosen.pop_back();
    }
}
int main() {
    for(n=1;n<=5;++n) {
        rows.clear(); chosen.clear(); counts.fill(0); outside_tests.fill(0);
        min2.fill(99); min3.fill(99);
        int power=1;
        for(int i=0;i<n;++i) power*=3;
        for(int k=0;k<power;++k) {
            int t=k, first=0; Row a{};
            for(int i=0;i<n;++i) {
                a[i]=t%3-1; t/=3;
                if(!first && a[i]) first=a[i];
            }
            if(first>0) rows.push_back(a);
        }
        assert((int)rows.size()==(power-1)/2);
        adj.assign(rows.size(),vector<int>(rows.size()));
        for(int i=0;i<(int)rows.size();++i) for(int j=i+1;j<(int)rows.size();++j)
            adj[i][j]=compatible(rows[i],rows[j]);
        vector<int> all(rows.size()); iota(all.begin(),all.end(),0);
        visit(all);
        cout<<"rank "<<n<<" normalized_vectors "<<rows.size()<<"\n";
        for(int d=0;d<100;++d) if(counts[d]) {
            cout<<"  abs_det "<<d<<" boards "<<counts[d]<<" outside "<<outside_tests[d];
            if(d) cout<<" min_mod2_rank "<<min2[d]<<" min_mod3_rank "<<min3[d];
            cout<<"\n";
        }
    }
    cout<<"All outside-column exchanges strictly descend.\n";
}
