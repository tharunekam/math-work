// Verify each resumed physical DFS tape without assuming its frontier.
#define main prior_full_tree_main
#include "verify-cover.cpp"
#undef main
void consume(istream& tape, const Space& state, vector<int>& path,
             vector<vector<int>>& open, long long& nodes, long long& leaves) {
  int g=tape.get();
  if(g==EOF){open.push_back(path);return;}
  if(g<0 || g>=groupCount || state.groups&(uint64_t(1)<<g))throw runtime_error("bad native branch");
  ++nodes;bool found=false;
  for(const int i:grouped[g]){
    const auto& m=catalogue[i];
    if(!admitGeometry(state,m)||!admissibleSigns(state,m))continue;
    found=true;Space next=state;selectMark(next,i);path.push_back(i);
    consume(tape,next,path,open,nodes,leaves);path.pop_back();
  }
  if(!found)++leaves;
}
vector<int> pathFrom(istream& source){
  int n;if(!(source>>n)||n<2||n>37)throw runtime_error("bad path length");
  vector<int> p(n);for(int &v:p)if(!(source>>v))throw runtime_error("short path");
  return p;
}
int main(int argc,char** argv){
  if(argc!=6)return 2;
  const int mark=stoi(argv[4]);const set<int> permitted={343,344,345,346,347,348,349,350,351,352,353,354,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,9197,9198,9199,9276,9277};
  if(!permitted.contains(mark))return 3;
  Space base=load(argv[1],argv[2],argv[3]);selectMark(base,1572);selectMark(base,mark);
  for(auto& group:grouped)group.erase(remove_if(group.begin(),group.end(),[&](int id){return !admitGeometry(base,catalogue[id]);}),group.end());
  ifstream requests(argv[5]);if(!requests)return 4;
  long long allNodes=0,allLeaves=0,allArcs=0;size_t packages=0;
  while(requests>>ws && requests.peek()!=EOF){
    string filename;long long wantNodes,wantLeaves;size_t wantCount;
    if(!(requests>>filename>>wantNodes>>wantLeaves>>wantCount))throw runtime_error("short metadata");
    auto path=pathFrom(requests);if(path[0]!=1572||path[1]!=mark)throw runtime_error("branch ownership");
    vector<vector<int>> expected;for(size_t j=0;j<wantCount;j++)expected.push_back(pathFrom(requests));
    Space state=base;for(size_t j=2;j<path.size();j++)selectMark(state,path[j]);
    ifstream tape(filename,ios::binary);if(!tape)throw runtime_error("missing tape");
    long long nodes=0,leaves=0;vector<vector<int>> open;
    consume(tape,state,path,open,nodes,leaves);
    if(tape.get()!=EOF||open!=expected||nodes!=wantNodes||leaves!=wantLeaves)throw runtime_error("frontier or counting mismatch");
    ++packages;allNodes+=nodes;allLeaves+=leaves;allArcs+=open.size();
  }
  if(allArcs+1!=static_cast<long long>(packages))throw runtime_error("unclosed packet graph");
  cout<<packages<<" "<<allNodes<<" "<<allLeaves<<" "<<allArcs<<"\n";
}

