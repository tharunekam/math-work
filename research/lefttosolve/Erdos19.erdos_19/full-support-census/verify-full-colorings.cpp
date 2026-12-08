#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int clique(const vector<int>&a,int candidates,int need){
 if(!need)return true;
 while(popcount(unsigned(candidates))>=need){
   int v=countr_zero(unsigned(candidates));candidates&=candidates-1;
   if(clique(a,candidates&a[v],need-1))return true;
 }
 return false;
}
bool five(const vector<int>&a,int left,int k){
 if(!left||popcount(unsigned(left))<=k)return true;
 if(!k)return false;
 int v=countr_zero(unsigned(left));
 int available=(left&~(1<<v))&~a[v];
 for(int s=available;;s=(s-1)&available){
   bool independent=true;
   for(int z=s;z;z&=z-1)if(a[countr_zero(unsigned(z))]&s){independent=false;break;}
   if(independent&&five(a,left^(1<<v)^s,k-1))return true;
   if(s==0)break;
 }return false;
}
int main(int argc,char **argv){
 assert(argc==3);int r=stoi(argv[1]);ifstream models(argv[2]);assert(models);
 int64_t index=0,withClique=0,blocksTotal=0;int maxTrial=0;string m,c;
 while(getline(models,m)){
   assert(getline(cin,c));replace(m.begin(),m.end(),',',' ');istringstream masks(m),cert(c);
   vector<int> lines(r),colors(r);int64_t id;int trial;
   array<int,13> labels;assert(cert>>id>>trial);assert(id==index);maxTrial=max(maxTrial,trial);
   for(int &x:labels)assert(cert>>x);
   auto sortedLabels=labels;sort(sortedLabels.begin(),sortedLabels.end());for(int j=0;j<13;j++)assert(sortedLabels[j]==j);
   for(int &x:colors)assert(cert>>x);string unused;assert(!(cert>>unused));
   int full=0,cost=0;for(int &x:lines){assert(masks>>x);int t=popcount(unsigned(x));assert(3<=t&&t<=5);full|=x;cost+=t*(t-1)/2-1;}
   assert(!(masks>>unused));assert(full==8191&&cost<=23);
   vector<int>a(r);
   for(int j=0;j<r;j++)for(int i=0;i<j;i++){
     int t=popcount(unsigned(lines[i]&lines[j]));assert(t<=1);
     if(t){a[i]|=1<<j;a[j]|=1<<i;}
   }
   bool six=clique(a,(1<<r)-1,6);if(six)withClique++;else assert(!five(a,(1<<r)-1,5));
   for(int j=0;j<13;j++)for(int i=0;i<j;i++){
     int edge=(1<<j)|(1<<i),matches=0;
     for(int k=0;k<r;k++)if((lines[k]&edge)==edge)matches++;
     assert(matches<=1);
     if(!matches){lines.push_back(edge);colors.push_back((labels[i]+labels[j])%13);}
   }
   assert(lines.size()>=55);array<int,13>taken{};
   for(size_t i=0;i<lines.size();i++){assert(0<=colors[i]&&colors[i]<13&&!(taken[colors[i]]&lines[i]));taken[colors[i]]|=lines[i];}
   blocksTotal+=lines.size();index++;
 }
 assert(!getline(cin,c));cout<<"rank="<<r<<" models="<<index<<" has_clique6="<<withClique<<" no_clique6="<<index-withClique<<" total_lines_colored="<<blocksTotal<<" max_trial="<<maxTrial<<"\n";
}
