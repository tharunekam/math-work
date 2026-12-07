// Resume a bounded physical search below one exact native marking prefix.
// One output byte per branching group. Unvisited children are emitted as paths.
#define main original_exact_main
#include "exact.cpp"
#undef main


// All removals are permanent. Restrict the update lists to viable geometric
// bits at this particular parent; keep the old geometric group counts exact.
void configureFixedParent(const State& parent){
  for(int g=0;g<G;++g)for(int w=0;w<words;++w)
    if(parent.viable[w]&groupRows[g][w])activeGroupWords[g].push_back(w);
  for(auto& list:rowsShort)erase_if(list,[&](int i){return !test(parent.viable,i);});
  for(int i=0;i<int(M.size());i++)if(test(parent.viable,i))fullOptions[i]=optionsFor(parent,i);
  fixedShortCount=parent.shorts.size();
}

struct Packet {
  long long limit=0, nodes=0, leaves=0;
  ostream& proof;
  ostream& remainder;
  vector<int> path;
  void visit(const State& state) {
    const auto [group, rows]=choose(state);
    if(group<0){
      remainder<<"W";for(int id:path)remainder<<' '<<id;remainder<<'\n';
      throw runtime_error("complete marked packing");
    }
    ++nodes;proof.put(static_cast<char>(group));
    if(rows.empty())++leaves;
    for(int id:rows){
      path.push_back(id);
      if(nodes==limit){
        remainder<<"O";for(int i:path)remainder<<' '<<i;remainder<<'\n';
      }else{
        State next=state;add(next,id);visit(next);
      }
      path.pop_back();
    }
  }
};
int main(int argc,char** argv){
  if(argc!=5)return 2;
  const set<int> permitted={343,344,345,346,347,348,349,350,351,352,353,354,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,9197,9198,9199,9276,9277};
  const int rootId=stoi(argv[4]);if(!permitted.contains(rootId))return 8;
  State base=initialize(argv[1],argv[2],argv[3]);
  for(int id:{1572,rootId}){if(!test(base.viable,id)||!signedFits(base,id))return 9;add(base,id);}
  configureFixedParent(base);
  string line;
  while(getline(cin,line)){
    istringstream request(line);long long budget;string name;
    if(!(request>>budget>>name)||budget<1)return 3;
    State current=base;int id;vector<int> ids;
    int first,second;if(!(request>>first>>second)||first!=1572||second!=rootId)return 10;ids={first,second};
    while(request>>id){
      if(id<0||id>=int(M.size())||!test(current.viable,id)||!signedFits(current,id))return 4;
      ids.push_back(id);add(current,id);
    }
    if(ids.size()<2||ids[0]!=1572||ids[1]!=rootId)return 5;
    ofstream proof(name+".bin",ios::binary),rest(name+".open");
    Packet p{budget,0,0,proof,rest,ids};
    p.visit(current);proof.close();rest.close();if(!proof||!rest)return 6;
    cout<<p.nodes<<" "<<p.leaves<<'\n'<<flush;
  }
}

