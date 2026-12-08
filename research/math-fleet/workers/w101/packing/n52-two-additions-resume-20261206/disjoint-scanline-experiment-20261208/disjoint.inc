// Exact scanline relaxation: distribute distinct labels to all free runs at once.
// Each selected label contributes either n or n+1 to exactly one run.
bool assignRuns(vector<int> r,U rem) {
 while(!r.empty() && r.back()==0) r.pop_back();
 if(r.empty()) return true;
 if(!rem) return false;
 int total=accumulate(r.begin(),r.end(),0);
 if(!cachedReach(rem)[total]) return false;
 if(r.size()==1) return true;
 // Every nonempty run must be assigned distinct labels.
 int i=low(rem); // branch on largest available label to reduce branching
 for(U m=rem;m;m&=m-1) if(labels[low(m)]>labels[i]) i=low(m);
 int n=labels[i]; U rest=rem^bit(i);
 // If this label is too long for every run, it must be skipped.
 if(assignRuns(r,rest)) return true;
 for(size_t j=0;j<r.size();j++) {
  if(j && r[j]==r[j-1]) continue;
  for(int d:{n,n+1}) if(d<=r[j]) {
   auto q=r; q[j]-=d; sort(q.begin(),q.end(),greater<int>());
   if(assignRuns(q,rest)) return true;
  }
 }
 return false;
}
struct RunKey {U rem; vector<int> runs; bool operator==(RunKey const& o)const{return rem==o.rem&&runs==o.runs;}};
struct RunHash {size_t operator()(RunKey const& k)const {size_t h=k.rem; for(int x:k.runs)h=h*1000003+x;return h;}};
static unordered_map<RunKey,bool,RunHash> runCache;
static vector<int> runCacheLabels;
bool disjointRuns(vector<int> r,U rem) {
 if(r.size()<2) return r.empty()||cachedReach(rem)[r[0]];
 if(runCacheLabels!=labels){runCache.clear();runCacheLabels=labels;}
 sort(r.begin(),r.end(),greater<int>()); RunKey key{rem,r};
 auto it=runCache.find(key); if(it!=runCache.end())return it->second;
 bool ok=assignRuns(r,rem); if(runCache.size()<1000000)runCache.emplace(move(key),ok);return ok;
}
bool disjointLine(const B& b,U rem) {
 if(!unionSubsetsLine(b,rem))return false;
 R ev{}; int starts[S+1], count=0;
 for(int y=0;y<S;y++) {
  if(y&&b[y]==b[y-1])continue;
  starts[count++]=y;int start=-1;vector<int> runs;
  for(int k=0;k<4;k++) {
   U tr=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));ev[k]|=tr;
   while(tr){int x=64*k+low(tr);tr&=tr-1;if(x>S)break;if(start<0)start=x;else{runs.push_back(x-start);start=-1;}}
  }
  assert(start<0);if(!disjointRuns(runs,rem))return false;
 }
 starts[count]=S;
 for(int k=0;k<4;k++)for(U m=ev[k];m;m&=m-1){int q=low(m),x=64*k+q;if(x>=S)continue;int run=0;vector<int> runs;
  for(int i=0;i<count;i++) {if(b[starts[i]][k]&bit(q))run+=starts[i+1]-starts[i];else if(run){runs.push_back(run);run=0;}}
  if(run)runs.push_back(run);if(!disjointRuns(runs,rem))return false;
 }
 return true;
}
