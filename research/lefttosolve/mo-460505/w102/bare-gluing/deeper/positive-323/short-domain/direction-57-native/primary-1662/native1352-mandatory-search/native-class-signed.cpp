// With x inside a marked plane, membership of the other two points on a signed line is equivalent.
#define main positive_driver_main
#include "native-class-positive.cpp"
#undef main
struct SignedInstance {
  const Ground& g; array<int,N> d;
  vector<int> active,new_axes,work;
  vector<vector<int>> pos;
  unordered_map<int,Step> previous;
  vector<int> terminals;
  string reason;
  static int lit(int i,int type){return 2*i+(type-1);}
  SignedInstance(const Ground& ground,int s,int id):SignedInstance(ground,vector<pair<int,int>>{{s,id}}) {}
  SignedInstance(const Ground& ground,const vector<pair<int,int>>& extra):g(ground),d(g.base),pos(g.positives){
    for(auto [k,v]:g.bank.at({7,1352}))d[k]=d[g.opp[k]]=v;
    for(auto h:extra)for(auto [k,v]:g.bank.at(h)){
      if(d[k]>=0&&d[k]!=v)throw runtime_error("incompatible original native");
      if(d[k]<0){new_axes.push_back(k);new_axes.push_back(g.opp[k]);}
      d[k]=d[g.opp[k]]=v;
    }
    for(int a=1;a<N;a++)if(d[a]>=0)active.push_back(a);
  }
  int truth(int i)const{
    if(g.flags[i])return g.flags[i];
    if(previous.count(lit(i,1)))return 1;
    if(previous.count(lit(i,2)))return 2;
    return 0;
  }
  bool set_literal(int x,int y,int z,int type){
    if(truth(z)==type)return true;
    int i=z;
    do{
      int old=truth(i);
      if(old!=type){
        previous.emplace(lit(i,type),Step{x,y,z,i});
        if(old){terminals={lit(i,type),lit(i,old)};reason="opposite";return false;}
        work.push_back(lit(i,type));
        if(type==1){
          int f=i/N;pos[f].push_back(i%N);
          if(pos[f].size()==28){for(int a:pos[f])terminals.push_back(lit(f*N+a,1));reason="capacity";return false;}
        }
      }
      i=g.ring[i];
    }while(i!=z);
    return true;
  }
  bool center(int f,int x,const vector<int>& directions){
    const int off=f*N;
    for(int a:directions){
      int y=g.plus(x,a),z=g.plus(d[a],g.opp[g.plus(x,y)]);
      int vy=truth(off+y),vz=truth(off+z);
      if(vy&&vy!=vz&&!set_literal(off+x,off+y,off+z,vy))return false;
      if(vz&&!vy&&!set_literal(off+x,off+z,off+y,vz))return false;
    }return true;
  }
  void run(){
    for(int f=0;f<F;f++)for(int x:g.positives[f])if(!center(f,x,new_axes))return;
    for(size_t i=0;i<work.size();i++){
      if(previous.size()>500000){reason="bounded";return;}
      const int item=work[i],index=item/2,f=index/N,y=index%N,off=f*N;
      if(!(item&1)){if(!center(f,y,active))return;continue;}
      for(int x:pos[f]){
        int k=g.plus(x,g.opp[y]);if(d[k]<0)continue;
        int z=g.plus(d[k],g.opp[g.plus(x,y)]);
        if(truth(off+z)!=2&&!set_literal(off+x,index,off+z,2))return;
      }
    }
    reason="saturated";
  }
  void explain(int k,unordered_map<int,bool>& seen,vector<pair<Step,int>>& steps)const{
    int i=k/2,type=1+(k&1);
    if(g.flags[i]==type||seen[k])return;
    auto it=previous.find(k);if(it==previous.end())throw runtime_error("no recorded signed premise");
    seen[k]=true;Step s=it->second;
    explain(lit(s.x,1),seen,steps);explain(lit(s.y,type),seen,steps);steps.push_back({s,type});
  }
  void emit(int s,int id)const{
    cout<<"{\"mark\":"<<s<<",\"id\":"<<id;
    if(reason=="saturated"||reason=="bounded"){cout<<",\"status\":\""<<reason<<"\",\"added\":"<<previous.size()<<"}\n";return;}
    vector<pair<Step,int>> steps;unordered_map<int,bool> seen;
    for(int t:terminals)explain(t,seen,steps);
    cout<<",\"terminal\":\""<<reason<<"\",\"literals\":[";
    for(size_t i=0;i<terminals.size();i++){if(i)cout<<',';cout<<terminals[i];}
    cout<<"],\"steps\":[";
    for(size_t i=0;i<steps.size();i++){if(i)cout<<',';auto [q,v]=steps[i];cout<<'['<<q.x<<','<<q.y<<','<<q.z<<','<<q.destination<<','<<v<<']';}
    cout<<"]}\n";
  }
};
#ifndef W102_NATIVE_CLASS_PROJECTION
int main(int argc,char**argv){
  if(argc!=3){cerr<<"usage: native-class-signed DATA_DIR INPUT_TSV\n";return 2;}
  Ground g(argv[1]);ifstream in(argv[2]);int s,id;
  while(in>>s>>id){SignedInstance test(g,s,id);test.run();test.emit(s,id);cout.flush();}
  return 0;
}
#endif
