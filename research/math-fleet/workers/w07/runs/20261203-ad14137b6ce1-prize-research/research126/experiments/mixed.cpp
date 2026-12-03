#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Search {
  int q, n; mt19937 gen;
  vector<int> perm, counts, units, pos;
  vector<vector<int>> multiples;
  Search(int q0,int r,int seed):q(q0),n(r),gen(seed),perm(q),counts(q),pos(q){
    iota(perm.begin(),perm.end(),0);
    for(int u=1;u<=q;u++) if(gcd(u,q)==1){
      units.push_back(u);
      vector<int> row(q+1);
      for(int k=1;k<=q;k++)row[k]=(u*k)%q;
      multiples.push_back(row);
    }
  }
  void reset(int style){
    shuffle(perm.begin(),perm.end(),gen);
    if(style==1) stable_sort(perm.begin(),perm.end(),[&](int a,int b){return gcd(a,q)>gcd(b,q);});
    if(style==2) stable_sort(perm.begin(),perm.end(),[&](int a,int b){return gcd(a-1,q)>gcd(b-1,q);});
    if(style==3) stable_sort(perm.begin(),perm.end(),[&](int a,int b){return (a%6)<(b%6);});
    fill(counts.begin(),counts.end(),0);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++) ++counts[(perm[i]+perm[j])%q];
  }
  void change(int i,int j){
    int a=perm[i],b=perm[j];
    for(int v=0;v<n;v++){
      --counts[(perm[v]+a)%q];
      ++counts[((v==i?b:perm[v])+b)%q];
    }
    swap(perm[i],perm[j]);
  }
  double score(){
    double s=0.;
    for(const auto&row:multiples){
      int k=1;while(!counts[row[k]])k++;
      s+=1./k;
    }
    return q*s/(n*units.size());
  }
  bool primitive(){
    fill(pos.begin(),pos.end(),0);for(int i=0;i<n;i++)pos[perm[i]]=1;
    bool asym=false; for(int a=0;a<q;a++)if(pos[a]!=pos[(q-a)%q]) asym=true;
    if(!asym)return false;
    // Reject pullbacks and dilations of smaller patterns.
    int g=q;for(int i=0;i<n;i++)g=gcd(g,(2*perm[0])%q),g=gcd(g,abs(perm[i]-perm[0]));
    if(g>1)return false;
    for(int d=1;d<q;d++)if(q%d==0){
      bool ok=true;
      for(int a=0;a<q;a++)if(pos[a]!=pos[(a+d)%q]){ok=false;break;}
      if(ok)return false;
    }
    return true;
  }
  void run(int trials,int steps){
    double best=99.0;vector<int> witness;
    uniform_real_distribution<> rand(0,1);
    for(int t=0;t<trials;t++){
      reset(t%5); double v=score();
      for(int h=0;h<steps;h++){
        int i=gen()%n,j=n+gen()%(q-n);
        change(i,j);double w=score();
        const double temp=(0.1/n)*exp(-4.0*h/steps);
        if(w<v || rand(gen)<exp((v-w)/temp))v=w;else{change(i,j);continue;}
        if(w<best-1e-11 && primitive()){
          best=w;witness.assign(perm.begin(),perm.begin()+n);
        }
      }
    }
    sort(witness.begin(),witness.end());
    cout<<q<<" "<<n<<" "<<best;
    for(auto a:witness)cout<<" "<<a;
    cout<<"\n"<<flush;
  }
};
int main(int argc,char**argv){
  for(int j=1;j<argc;j++){
    int q=atoi(argv[j]);
    vector<int> ns={2,3,4,5,6,7,8,9,10,q/12,q/10,q/8,q/6,q/5,q/4,q/3,q/2-1};
    sort(ns.begin(),ns.end());ns.erase(unique(ns.begin(),ns.end()),ns.end());
    for(int n:ns)if(n>=2 && n<=q/2){
      Search s(q,n,20261203+123*q+n);s.run(9,1400);
    }
  }
}
