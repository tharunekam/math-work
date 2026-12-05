// Exact all-cut short-row count, then a bound on how many rows one label can hit.
#include "model.hpp"
struct Event {int x;int row;int d; bool operator<(const Event& b) const{return x<b.x;}};
struct SweepResult {int charged,missing,ns;};
SweepResult examine(Model& m,const vector<Row>& rows,bool replay){
 const int K=rows.size();
 vector<pair<int,int>> events;
 vector<Event> direct;
 vector<int> score(2*m.q);
 for(int j=0;j<K;j++){
  const Row& row=rows[j];
  for(auto [a,b]:m.intersect({{0,m.V}},row)){events.emplace_back(a,1);events.emplace_back(b,-1);}
  auto v=row.vertex;sort(v.begin(),v.end());auto end=unique(v.begin(),v.end());
  for(auto it=v.begin();it!=end;it++)score[*it]++;
  if(replay){
   for(int y:row.y){
    int left=m.mod(m.V-y-row.r),right=m.mod(m.V-y);
    if(left<right){direct.push_back({left,j,1});direct.push_back({right,j,-1});}
    else{
     direct.push_back({0,j,1});direct.push_back({right,j,-1});
     direct.push_back({left,j,1});direct.push_back({m.V,j,-1});
    }
   }
  }
 }
 sort(events.begin(),events.end());
 int peak=0,h=0;
 for(size_t i=0;i<events.size();){
  int x=events[i].first;while(i<events.size()&&events[i].first==x)h+=events[i++].second;
  if(x<m.V)peak=max(peak,h);
 }
 if(replay){
  // Count raw arcs separately and update the number of distinct active rows.
  sort(direct.begin(),direct.end());vector<int> activity(K);
  int high=0,cur=0;
  for(size_t i=0;i<direct.size();){
   int x=direct[i].x;
   while(i<direct.size()&&direct[i].x==x){
    const auto& b=direct[i++];cur-=activity[b.row]>0;activity[b.row]+=b.d;cur+=activity[b.row]>0;
   }
   if(x<m.V)high=max(high,cur);
  }
  assert(high==peak);
 }
 int charged=K-peak;
 sort(score.rbegin(),score.rend());
 int n=0,sum=0;while(sum<charged)sum+=score[n++];
 return {charged,n,K};
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int q=atoi(argv[1]),K=atoi(argv[2]),L=atoi(argv[3]);bool replay=atoi(argv[4]);
 Model m(q,q==128?0x402b:q==512?0x40027:0x400003);
 if(!L)L=m.V/16;
 vector<int> hist(K+1),fewest;int mn=K,minCharge=K,minRows=K,maxR=0;
 for(int a=0;a<m.V;a++){
  vector<Row> rows;rows.reserve(K);
  for(int r=1;r<=L&&(int)rows.size()<K;r++){
   Row z;if(m.row(a,r,z))rows.push_back(z);
  }
  if(!rows.empty())maxR=max(maxR,rows.back().r);
  auto result=examine(m,rows,replay);hist[result.missing]++;
  if(result.missing<mn){mn=result.missing;fewest.clear();}
  if(result.missing==mn && fewest.size()<24)fewest.push_back(a);
  minCharge=min(minCharge,result.charged);minRows=min(minRows,result.ns);
 }
 cout<<"{\"q\":"<<q<<",\"period\":"<<m.V<<",\"max_rows\":"<<K<<",\"r_limit\":"<<L<<",\"minimum_considered_rows\":"<<minRows
     <<",\"max_r_used\":"<<maxR<<",\"minimum_simultaneously_charged\":"<<minCharge<<",\"minimum_omissions\":"<<mn
     <<",\"rechecked_all_event_sweeps\":"<<(replay?"true":"false")<<",\"histogram\":[";
 for(size_t j=0;j<hist.size();j++){if(j)cout<<",";cout<<hist[j];}
 cout<<"],\"first_minimum_examples\":[";
 for(size_t j=0;j<fewest.size();j++){if(j)cout<<",";cout<<fewest[j];}
 cout<<"]}"<<endl;
}
