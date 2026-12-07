#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Clause{int size,weight=1;array<vector<int>,3> coefficients;array<int,3> residual{};};
int main(int argc,char**argv){
 int n,m;cin>>n>>m;vector<Clause>C(m);for(auto &c:C){cin>>c.size;for(int j=0;j<c.size;j++){string s;cin>>s;for(char a:s)c.coefficients[j].push_back(a-'0');}}
 mt19937 rng(20261207);int best=10000;
 for(int start=0;start<(argc>1?stoi(argv[1]):300);start++){
   vector<int>x(n);for(auto&v:x)v=rng()%3;for(auto& c:C){c.weight=1;for(int j=0;j<c.size;j++){int v=c.coefficients[j][n];for(int i=0;i<n;i++)v+=c.coefficients[j][i]*x[i];c.residual[j]=v%3;}}
   for(int step=0;step<5000;step++){
     vector<int>bad;for(int k=0;k<m;k++){auto&c=C[k];bool b=true;for(int j=0;j<c.size;j++)if(c.residual[j])b=false;if(b)bad.push_back(k);}
     if(bad.empty()){cout<<start<<' '<<step<<' ';for(auto v:x)cout<<v;cout<<endl;return 0;}
     if(int(bad.size())<best){best=bad.size();cerr<<"best "<<best<<" restart "<<start<<" step "<<step<<endl;}
     int select=bad[rng()%bad.size()];int bestCost=1<<30;vector<pair<int,int>>opts;
     for(int i=0;i<n;i++)for(int delta:{1,2}){
       auto &target=C[select];bool moves=false;for(int j=0;j<target.size;j++)if(target.coefficients[j][i])moves=true;if(!moves)continue;
       int score=0;for(auto &c:C){bool dead=true;for(int j=0;j<c.size;j++)if((c.residual[j]+delta*c.coefficients[j][i])%3){dead=false;break;}if(dead)score+=c.weight;}
       if(score<bestCost){bestCost=score;opts.clear();}if(score==bestCost)opts.push_back({i,delta});}
     if(opts.empty())return 2;
     auto [i,delta]=opts[rng()%opts.size()];if(step%7==6)for(int k:bad)C[k].weight++;
     if(step%57==56){i=rng()%n;delta=1+rng()%2;}
     x[i]=(x[i]+delta)%3;for(auto& c:C)for(int j=0;j<c.size;j++)c.residual[j]=(c.residual[j]+delta*c.coefficients[j][i])%3;
   }
 }
 return 1;
}
