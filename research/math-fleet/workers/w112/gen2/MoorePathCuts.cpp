// Deterministic exclusion of rooted marked paths by actual physical cut minors.
// The inputs are p A sectors containing q marks and q B sectors containing p.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int maxLabel=22, maxOrder=5;
using Counts=array<int,maxLabel>;
using Matrix=array<array<long long,maxOrder>,maxOrder>;

long long determinant(Matrix M,int n) {
    long long prev=1, sign=1;
    for(int k=0;k<n-1;k++){
        int a=k; while(a<n && !M[a][k]) a++;
        if(a==n) return 0;
        if(a!=k){swap(M[a],M[k]);sign=-sign;}
        for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)
            M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])/prev;
        prev=M[k][k];
    }
    return sign*M[n-1][n-1];
}
struct Screen {
    int p,q,n,maxDepth,order;
    long long budget,visits=0;
    vector<Counts> prefix;
    vector<pair<int,int>> marks,longest;
    vector<long long> depth,cutAt;
    long long truncated=0,accepted=0;
    Counts total{};
    Screen(int a,int b,int d,int s,long long lim):p(a),q(b),n(a+b),maxDepth(d),order(s),budget(lim),depth(d+1),cutAt(s+1) {
        for(int i=0;i<n;i++)total[i]=i<p?q:p;
        prefix.push_back({});
    }
    bool hasUnit(const vector<int>& choice) {
        int m=choice.size()+1;
        vector<array<int,maxOrder>> rows;
        for(int i=0;i<n;i++){
            array<int,maxOrder> r{};
            r[0]=total[i];
            for(int j=1;j<m;j++)r[j]=prefix[choice[j-1]][i];
            if(find(rows.begin(),rows.end(),r)==rows.end()) rows.push_back(r);
        }
        Matrix M{};
        auto rec=[&](auto self,int l,int pos)->bool {
            if(l>=m)return llabs(determinant(M,m))==1;
            if(l>=maxOrder)abort();
            for(int i=pos;i<=(int)rows.size()-(m-l);i++){
                for(int j=0;j<m;j++)M[l][j]=rows[i][j];
                if(self(self,l+1,i+1))return true;
            }
            return false;
        };
        return rec(rec,0,0);
    }
    bool newCutUnit(int d) {
        for(int size=1;size<=min(order-1,d);size++){
            vector<int> choice;
            auto choose=[&](auto self,int pos)->bool {
                if((int)choice.size()==size-1){
                    choice.push_back(d);
                    bool good=hasUnit(choice);
                    choice.pop_back();
                    return good;
                }
                for(int x=pos;x<=d-(size-1-(int)choice.size());x++){
                    choice.push_back(x);
                    bool good=self(self,x+1);
                    choice.pop_back();
                    if(good)return true;
                }
                return false;
            };
            if(choose(choose,1)){cutAt[size+1]++;return true;}
        }
        return false;
    }
    void grow(int usedA,int usedB){
        int d=marks.size(); depth[d]++; visits++;
        if(d && newCutUnit(d))return;
        if((int)longest.size()<d)longest=marks;
        if(d==p*q-1){accepted++;return;}
        if(d==maxDepth||visits>=budget){truncated++;return;}
        const Counts current=prefix.back();
        for(int i=0;i<min(p,usedA+1);i++) for(int j=0;j<min(q,usedB+1);j++){
            if(current[i]==q||current[p+j]==p)continue;
            Counts next=current;next[i]++;next[p+j]++;
            marks.emplace_back(i,j);prefix.push_back(next);
            grow(max(usedA,i+1),max(usedB,j+1));
            prefix.pop_back();marks.pop_back();
        }
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]),d=atoi(argv[3]),s=atoi(argv[4]);
    long long lim=atoll(argv[5]);
    if(a<2||b<2||a+b>maxLabel||d<1||d>=a*b||s<2||s>maxOrder||a>10||b>10) return 3;
    Screen test(a,b,d,s,lim);test.grow(0,0);
    cout<<"p "<<a<<" q "<<b<<" max_depth "<<d<<" max_order "<<s<<" budget "<<lim<<"\n";
    cout<<"visits "<<test.visits<<" unresolved_truncations "<<test.truncated<<" full_avoiding_paths "<<test.accepted<<" longest_unexcluded_prefix "<<test.longest.size()<<"\n";
    cout<<"visits_by_depth";for(auto x:test.depth)cout<<" "<<x;cout<<"\nfirst_unit_by_order";for(auto x:test.cutAt)cout<<" "<<x;cout<<"\nlongest";for(auto [i,j]:test.longest)cout<<" "<<i<<","<<j;cout<<"\n";
}
