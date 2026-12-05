#include <bits/stdc++.h>
using namespace std;
using B=bitset<128>;
int add9(int a,int b){return (a%3+b%3)%3+3*((a/3+b/3)%3);}
int neg9(int a){return add9(a,a);}
int mul9(int a,int b){return (a%3*(b%3)+6-a/3*(b/3))%3+3*((a%3*(b/3)+a/3*(b%3))%3);}
int pow9(int x,int n){int a=1;for(;n;n--)a=mul9(a,x);return a;}
int pack(int h,int r,int u,int t){return h+9*r+27*u+243*t;}
int negv[2187], plusv[2187][2187],canon[2187];
int addv(int a,int b){int z=0,k=1;for(int i=0;i<7;i++,k*=3,a/=3,b/=3)z+=((a%3+b%3)%3)*k;return z;}
struct Solver{B pairf[108],triple[108][108];uint64_t nodes=0;int target=12; vector<int> chosen,answer; bool stopped=false; uint64_t limit=20000000;
 int color(B R){int c=0;while(R.any()){++c;B Q=R;while(Q.any()){int a=Q._Find_first();R.reset(a);Q.reset(a);Q&=pairf[a];}}return c;}
 bool rec(B R){nodes++;if(nodes>=limit){stopped=true;return false;}if(chosen.size()>=target){answer=chosen;return true;}if(R.count()+chosen.size()<target||color(R)+chosen.size()<target)return false;
 while(R.any()){if(R.count()+chosen.size()<target)return false;int a=-1,score=-1;for(int j=R._Find_first();j<108;j=R._Find_next(j)){int s=(R&pairf[j]).count();for(int v:chosen)s+=(R&triple[j][v]).count();if(s>score)score=s,a=j;}R.reset(a);B R2=R&~pairf[a];for(int v:chosen)R2&=~triple[a][v];chosen.push_back(a);if(rec(R2))return true;chosen.pop_back();if(stopped)return false;}
 return false;
 }
};
int main(int argc,char**argv){int beta=atoi(argv[1]),gamma=atoi(argv[2]);int target=argc>3?atoi(argv[3]):12; for(int a=0;a<2187;a++){negv[a]=addv(a,a);canon[a]=min(a,negv[a]);for(int b=0;b<2187;b++)plusv[a][b]=addv(a,b);}int ids[2187];fill(ids,ids+2187,-1);vector<int>points;int ts[]={1,3,4,7};for(int i=0;i<4;i++){int t=ts[i];for(int d=0;d<3;d++)for(int c=0;c<9;c++)for(int u=0;u<9;u++){int h=add9(c,neg9(mul9(mul9(u,u),pow9(t,7)))); if(beta)h=add9(h,mul9(pow9(u,3),pow9(t,6)));int z=mul9(u,pow9(t,2));int r=(d+gamma*((z%3)*2))%3;int x=canon[pack(h,r,u,t)];if(ids[x]!=-1)abort();ids[x]=i*27+d*9+c;points.push_back(x);}}
 Solver s;s.target=target; B R;for(int i=0;i<108;i++)R.set(i);set<array<int,3>>edges;for(int i=0;i<(int)points.size();i++)for(int j=i+1;j<(int)points.size();j++)for(int sign:{1,-1}){int x=points[i],y=points[j];int z=canon[plusv[x][sign==1?y:negv[y]]];if(ids[z]<0)continue;array<int,3>e={ids[x],ids[y],ids[z]};sort(e.begin(),e.end());edges.insert(e);}int count1=0,count2=0,count3=0;for(auto e:edges){auto [a,b,c]=e;if(a==c){R.reset(a);count1++;}else if(a==b||b==c){s.pairf[a].set(c);s.pairf[c].set(a);count2++;}else{count3++;s.triple[a][b].set(c);s.triple[b][a].set(c);s.triple[a][c].set(b);s.triple[c][a].set(b);s.triple[b][c].set(a);s.triple[c][b].set(a);}}cout<<"parameters "<<beta<<" "<<gamma<<" edges "<<count1<<" "<<count2<<" "<<count3<<" allowed "<<R.count()<<endl;
 bool found=s.rec(R);cout<<"target "<<target<<" found "<<found<<" stopped "<<s.stopped<<" nodes "<<s.nodes<<" witness ";for(int x:s.answer)cout<<x<<",";cout<<endl;
}
