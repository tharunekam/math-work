// Resume a bounded physical search below one exact native marking prefix.
// One output byte per branching group. Unvisited children are emitted as paths.
#define main original_exact_main
#if __has_include("exact.cpp")
#include "exact.cpp"
#else
#include "../exact.cpp"
#endif
#undef main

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
  if(argc!=4)return 2;
  const State base=initialize(argv[1],argv[2],argv[3]);
  string line;
  while(getline(cin,line)){
    istringstream request(line);long long budget;string name;
    if(!(request>>budget>>name)||budget<1)return 3;
    State current=base;int id;vector<int> ids;
    while(request>>id){
      if(id<0||id>=int(M.size())||!test(current.viable,id)||!signedFits(current,id))return 4;
      ids.push_back(id);add(current,id);
    }
    if(ids.size()<2||ids[0]!=1572||(ids[1]!=9171&&ids[1]!=9172))return 5;
    ofstream proof(name+".bin",ios::binary),rest(name+".open");
    Packet p{budget,0,0,proof,rest,ids};
    p.visit(current);proof.close();rest.close();if(!proof||!rest)return 6;
    cout<<p.nodes<<" "<<p.leaves<<'\n'<<flush;
  }
}
