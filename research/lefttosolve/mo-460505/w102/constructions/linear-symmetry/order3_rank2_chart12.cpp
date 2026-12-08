#include <bits/stdc++.h>
using namespace std; using U=uint32_t;
int add[27][27], neg[27], canon[27]; vector<int> q={1,22,7,25}; struct S{U m; vector<int> v;}; vector<S> rows[10];
int enc(int a,int b,int c){return a+3*b+9*c;} int d(int x,int j){return j==0?x%3:j==1?x/3%3:x/9;}
int main(int argc,char**argv){if(argc>1){string t=argv[1];if(t=="double")q={13,22,16,25};if(t=="single")q={13,22,7,25};}for(int x=0;x<27;x++)for(int y=0;y<27;y++)add[x][y]=enc((d(x,0)+d(y,0))%3,(d(x,1)+d(y,1))%3,(d(x,2)+d(y,2))%3);for(int x=0;x<27;x++){neg[x]=add[x][x];canon[x]=x;for(int j=0;j<3;j++)if(d(x,j)){if(d(x,j)==2)canon[x]=neg[x];break;}}
for(int mask=0;mask<(1<<18);mask++){int z=mask; vector<int> v;U m=0;for(int w=0;w<9;w++,z>>=2)if(z&3){int x=3*w+(z&3)-1;v.push_back(x);m|=1u<<x;}bool ok=true;for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++){int diff=canon[add[v[i]][neg[v[j]]]];if(find(q.begin(),q.end(),diff)!=q.end())ok=false;for(int k=0;k<j;k++){int sum=add[add[v[i]][v[j]]][v[k]];if(sum/3==0&&sum%3!=1)ok=false;}}if(ok)rows[v.size()].push_back({m,v});}
for(int i=0;i<10;i++)cout<<rows[i].size()<<' ';cout<<endl;for(int i=6;i<10;i++)assert(rows[i].empty()); auto &R=rows[4];int n=R.size();vector<int> ds={1,3,4,7}; vector<vector<U>> T(4,vector<U>(n*n));vector<unordered_map<U,vector<int>>> C(4);U full=(1u<<27)-1;
for(int h=0;h<4;h++){int p=3*ds[h];U bad[27][27];for(int x=0;x<27;x++)for(int y=0;y<27;y++){int s=neg[add[x][y]];bad[x][y]=(1u<<s)|(1u<<add[s][add[2][p]])|(1u<<add[s][add[2][neg[p]]]);} // f sum=2, w sum= +/-p
 auto forb=[&](const S&a,const S&b){U m=0;for(int x:a.v)for(int y:b.v)m|=bad[x][y];return m;};for(auto [a,b,c]:{array<int,3>{5,5,3},array<int,3>{5,4,4},array<int,3>{5,5,2},array<int,3>{5,4,3},array<int,3>{4,4,4}}){long long checks=0,yes=0;for(auto&x:rows[a])for(auto&y:rows[b]){U f=forb(x,y);for(auto&z:rows[c]){checks++;if(!(z.m&f))yes++;}}cout<<"line "<<ds[h]<<" sizes "<<a<<b<<c<<" checked "<<checks<<" allowed "<<yes<<endl;}}
}
