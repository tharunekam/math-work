// Enumerate 139-cell parity halves subject to the original APs and staged density bounds.
#include <array>
#include <bitset>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Set=std::bitset<139>;
struct Need{Set cells;int least;};
std::vector<Need> constraints;
std::array<std::array<Set,139>,139> forbid;
using Clock=std::chrono::steady_clock;
Clock::time_point started;
unsigned long long nodes=0,models=0;
FILE* out;int budget;
void record(Set r){
 ++models;
 if(models<=2000000){
  for(int i=0;i<139;i++)if(r[i])std::fprintf(out,"%d ",i);
  std::fprintf(out,"\n");
 }
}
void search(Set red,Set banned){
 ++nodes;
 if((nodes&32767)==0 && Clock::now()-started>std::chrono::seconds(budget)){
  std::fprintf(stderr,"time limit: nodes=%llu models=%llu\n",nodes,models);std::exit(3);
 }
 int left=11-int(red.count());if(left<0)return;
 Set pivot;int best=140,required=0;
 Set free=~(banned|red),forces;
 for(auto &c:constraints){
  int remaining=c.least-int((red&c.cells).count());if(remaining<=0)continue;
  if(remaining>left)return;
  Set available=free&c.cells;int number=available.count();
  if(number<remaining)return;
  if(number==remaining)forces|=available;
  // Any one of the first (number-remaining+1) available positions must be selected.
  int score=number-remaining+1;
  if(score<best){best=score;pivot=available;required=remaining;}
 }
 if(forces.any()){
  for(int i=forces._Find_first();i<139;i=forces._Find_next(i)){
   if(banned[i])return;
   for(int j=red._Find_first();j<139;j=red._Find_next(j))banned|=forbid[i][j];
   red.set(i);
  }
  search(red,banned);return;
 }
 if(best==140){if(!left)record(red);else{std::fprintf(stderr,"unexpected unforced completion\n");std::exit(2);}return;}
 int options=pivot.count()-required+1;
 for(int i=pivot._Find_first();i<139&&options--;i=pivot._Find_next(i)){
  Set branch=banned;
  for(int j=red._Find_first();j<139;j=red._Find_next(j))branch|=forbid[i][j];
  Set r=red;r.set(i);search(r,branch);banned.set(i);
 }
}
int main(int argc,char** argv){
 budget=argc>1?std::atoi(argv[1]):90;started=Clock::now();out=std::fopen("weak139-candidates.txt","w");
 for(int a=0;a<139;++a)for(int b=0;b<139;++b)if(a!=b){
  auto &v=forbid[a][b];if(0<=2*a-b&&2*a-b<139)v.set(2*a-b);
  if(0<=2*b-a&&2*b-a<139)v.set(2*b-a);if((a+b)%2==0)v.set((a+b)/2);
 }
 for(int d=1;16*d<139;d++)for(int a=0;a+16*d<139;a++){
  Set row;for(int k=0;k<17;k++)row.set(a+k*d);constraints.push_back({row,1});
 }
 { Set row;for(int j=0;j<=8;++j)row.set(j);constraints.push_back({row,1}); }
 for(auto [w,l]:std::array<std::pair<int,int>,7>{std::pair{34,2},{51,3},{69,4},{73,5},{85,6},{102,8},{138,11}}){
  for(int s=0;s+w<=139;s++){Set row;for(int k=0;k<w;k++)row.set(s+k);constraints.push_back({row,l});}
 }
 Set b;b.set(0);b.set(69);b.set(138);
 auto run=[&](Set red,Set barred){Set bad=barred;for(int i=red._Find_first();i<139;i=red._Find_next(i))for(int j=red._Find_next(i);j<139;j=red._Find_next(j))bad|=forbid[i][j];if((red&bad).none())search(red,bad);};
 // The first or last 102 have exactly eight whenever the complementary 37 have three.
 FILE* cat=std::fopen("exact102-native.txt","r");int pts[8],records=0;
 if(!cat)return 4;
 while(std::fscanf(cat,"%d %d %d %d %d %d %d %d",pts,pts+1,pts+2,pts+3,pts+4,pts+5,pts+6,pts+7)==8){
  ++records;
  for(int o:{0,37}){Set r,fixed=b;for(int i=0;i<102;i++)fixed.set(o+i);
   for(int k:pts)r.set(o+k);if((r&b).any())continue;run(r,fixed&~r);
  }
 }
 std::fclose(cat);std::fprintf(stderr,"102-pattern route records=%d nodes=%llu models=%llu\n",records,nodes,models);std::fflush(stderr);
 // Both ends then have exactly two. Every 17-term progression of each 37-cell end must be hit.
 std::vector<Set> pairs;
 for(int i=0;i<37;i++)for(int j=i+1;j<37;j++){Set v;v.set(i);v.set(j);bool ok=true;for(int d=1;16*d<37;d++)for(int a=0;a+16*d<37;a++){bool yes=false;for(int k=0;k<17;k++)yes|=v[a+k*d];if(!yes)ok=false;}if(ok)pairs.push_back(v);}
 int ordinal=0;
 for(Set lo:pairs){for(Set hi:pairs){
  auto r=lo|(hi<<102);auto fixed=b;for(int i=0;i<37;i++){fixed.set(i);fixed.set(102+i);}if((r&b).any())continue;run(r,fixed&~r);
 }++ordinal;if(ordinal%5==0){std::fprintf(stderr,"endpoint pairs %d/%zu nodes=%llu models=%llu\n",ordinal,pairs.size(),nodes,models);std::fflush(stderr);}}
 std::fclose(out);
 std::printf("complete nodes=%llu models_records=%llu constraints=%zu seconds=%.3f\n",nodes,models,constraints.size(),std::chrono::duration<double>(Clock::now()-started).count());
}
