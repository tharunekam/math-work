// Exact truncated transversal number for the selected rows at every (a,b).
#include "model.hpp"
struct Cover {
 vector<uint64_t> masks;
 vector<vector<int>> owners;
 bool possible(uint64_t need,int remaining) const{
  if(!need)return true;
  if(!remaining)return false;
  int j=__builtin_ctzll(need);
  for(int id:owners[j]){
   auto rest=need&~masks[id];
   if(remaining==1){if(!rest)return true;}
   else if(possible(rest,remaining-1))return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int q=atoi(argv[1]),K=atoi(argv[2]),L=atoi(argv[3]),target=atoi(argv[4]);
 assert(K<=64 && q==128 && L<=q*q/2);
 Model m(q,0x402b);vector<int> hist(target+1),fewest;int minimum=target;
 uint64_t segments=0,bcount=0;int maxR=0,sampleA=-1,sampleB=-1;
 for(int a=0;a<m.V;a++){
  Cover cover;cover.masks.resize(2*q);vector<pair<int,uint64_t>> changes;
  for(int r=1;r<=L&&(int)cover.owners.size()<K;r++){
   Row z;if(!m.row(a,r,z))continue;
   int j=cover.owners.size();auto bit=1ULL<<j;
   vector<int> own(z.vertex.begin(),z.vertex.end());
   sort(own.begin(),own.end());own.erase(unique(own.begin(),own.end()),own.end());
   for(int id:own)cover.masks[id]|=bit;
   cover.owners.push_back(move(own));maxR=max(maxR,r);
   for(auto [s,t]:m.intersect({{0,m.V}},z)){changes.emplace_back(s,bit);changes.emplace_back(t,bit);}
  }
  changes.emplace_back(0,0);changes.emplace_back(m.V,0);
  sort(changes.begin(),changes.end());
  size_t nr=cover.owners.size();uint64_t active=nr==64?~0ULL:(1ULL<<nr)-1;
  int best=target,where=0;
  for(size_t i=0;i<changes.size();){
   int x=changes[i].first;
   while(i<changes.size()&&changes[i].first==x)active^=changes[i++].second;
   if(i==changes.size())break;
   segments++;bcount+=changes[i].first-x;
   while(best>0&&cover.possible(active,best-1)){best--;where=x;}
  }
  hist[best]++;
  if(best<minimum){minimum=best;fewest.clear();sampleA=a;sampleB=where;}
  if(best==minimum&&fewest.size()<20)fewest.push_back(a);
 }
 assert(bcount==(uint64_t)m.V*m.V);
 cout<<"{\"q\":"<<q<<",\"period\":"<<m.V<<",\"max_rows\":"<<K<<",\"r_limit\":"<<L<<",\"target\":"<<target
     <<",\"covered_cut_pairs\":"<<bcount<<",\"constant_segments\":"<<segments<<",\"max_r_used\":"<<maxR
     <<",\"min_truncated_transversal\":"<<minimum<<",\"example_a\":"<<sampleA<<",\"example_b\":"<<sampleB<<",\"histogram\":[";
 for(size_t j=0;j<hist.size();j++){if(j)cout<<",";cout<<hist[j];}
 cout<<"],\"first_minimum_examples\":[";
 for(size_t j=0;j<fewest.size();j++){if(j)cout<<",";cout<<fewest[j];}
 cout<<"]}"<<endl;
}
