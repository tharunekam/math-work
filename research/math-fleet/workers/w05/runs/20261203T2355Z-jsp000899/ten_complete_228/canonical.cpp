#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct Canon{
 int n,c;int M[10][10]{},D[6][10]{},C[6]{},N[10][10]{},P[10]{};string best;vector<vector<int>> groups;
 void vertices(int k,int mask){if(!mask){string s;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)s+=char('0'+N[P[i]][P[j]]);if(best.empty()||s<best)best=s;return;}
 int b=-1,eq=0;for(int i=0;i<n;i++)if(mask>>i&1){int cmp=0;if(b>=0){for(int j=0;j<c&&!cmp;j++)cmp=D[C[j]][i]-D[C[j]][b];for(int j=0;j<k&&!cmp;j++)cmp=N[i][P[j]]-N[b][P[j]];}if(b<0||cmp<0){b=i;eq=1<<i;}else if(cmp==0)eq|=1<<i;}
 while(eq){int i=countr_zero((unsigned)eq);eq&=eq-1;P[k]=i;vertices(k+1,mask^(1<<i));}}
 void colors(int at,int h){if(h==(int)groups.size()){int rev[6]{};for(int j=0;j<c;j++)rev[C[j]]=j;for(int j=0;j<n;j++)for(int i=0;i<j;i++)N[i][j]=N[j][i]=rev[M[i][j]];vertices(0,(1<<n)-1);return;}
 auto g=groups[h];do{for(int j=0;j<(int)g.size();j++)C[at+j]=g[j];colors(at+g.size(),h+1);}while(next_permutation(g.begin(),g.end()));}
 Canon(int m,const string&w):n(m),c(0){int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int z=w[k++]-'0';c=max(c,z+1);D[z][i]++;D[z][j]++;M[i][j]=M[j][i]=z;}vector<pair<array<int,10>,int>> classes;for(int j=0;j<c;j++){array<int,10> a{};copy(D[j],D[j]+n,a.begin());sort(a.begin(),a.begin()+n);classes.push_back({a,j});}sort(classes.begin(),classes.end());for(int j=0;j<c;j++){if(j==0||classes[j].first!=classes[j-1].first)groups.emplace_back();groups.back().push_back(classes[j].second);}colors(0,0);}
};int main(int argc,char**argv){if(argc<3)return 1;ifstream in(argv[1]);ofstream out(argv[2]);string line;set<string>seen[11];while(getline(in,line)){int n=0;while(isdigit(line[n]))n++;int m=stoi(line.substr(0,n));string w=line.substr(n+1,m*(m-1)/2);seen[m].insert(Canon(m,w).best);}for(int n=8;n<=10;n++)for(const auto&s:seen[n])out<<n<<' '<<s<<'\n';cerr<<"exact_patterns="<<seen[8].size()<<','<<seen[9].size()<<','<<seen[10].size()<<'\n';}
