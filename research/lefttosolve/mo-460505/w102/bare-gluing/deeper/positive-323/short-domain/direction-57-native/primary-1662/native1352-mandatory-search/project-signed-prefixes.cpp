// Given one more required host, project its membership closure onto every remaining native-host mark.
#define W102_NATIVE_CLASS_PROJECTION
#include "native-class-signed.cpp"
#include <set>
#include <filesystem>
#include <sstream>
struct Hit {int x=-1,y=-1,z=-1;};
bool vectors_ok(const Table& a,const Table& b){
  int common=0;bool allzero=true,same=true;
  for(auto [x,u]:a)for(auto [y,v]:b)if(x==y){++common;same&=u==v;allzero&=u==0&&v==0;}
  return (common==13&&same)||(common<=1&&allzero);
}
string structure(const Ground& g,const SignedInstance& v,const Table& t,const vector<pair<int,int>>& prefix,
                 const vector<uint8_t>& neg){
  for(auto [d,s]:t){
    int c=N*d+s;
    if((neg[c>>3]>>(c%8))&1)return "negative";
    if(v.d[d]>=0&&v.d[d]!=s)return "signed";
  }
  if(!vectors_ok(g.bank.at({7,1352}),t))return "vector";
  for(const auto& row:prefix) if(!vectors_ok(g.bank.at(row),t))return "vector";
  vector<int> sh;for(int d=1;d<N;d++)if(d<g.opp[d]&&!v.d[d])sh.push_back(d);
  for(auto [a,s]:t)if(!s&&find(sh.begin(),sh.end(),a)==sh.end())sh.push_back(a);
  for(size_t j=0;j<sh.size();j++)for(size_t k=0;k<j;k++)for(int a:{g.plus(sh[j],sh[k]),g.plus(sh[j],g.opp[sh[k]])}){
    int z=min(a,g.opp[a]);if(find(sh.begin(),sh.end(),z)!=sh.end())return "cap";}
  return "";
}
int main(int argc,char**argv){
  if(argc!=4){cerr<<"usage: project-signed-prefixes DATA_DIR PREFIX_TSV OUTPUT_DIR\n";return 2;}
  const string dir=argv[1],out=argv[3];filesystem::create_directories(out);
  Ground g(dir);auto negative=read_exact<uint8_t>(dir+"/negative.u8",597872);
  ifstream tablefile(dir+"/authorized.tsv");int s,id;array<vector<int>,36> allowed;
  while(tablefile>>s>>id)allowed.at(s).push_back(id);
  ifstream roots(argv[2]);string line;
  while(getline(roots,line)){
    istringstream input(line);vector<pair<int,int>> prefix;
    set<int> selected={7};int mark,num;
    string stem, record="[";
    while(input>>mark){
      if(!(input>>num)||mark<0||mark>=36||!selected.insert(mark).second||!g.bank.count({mark,num}))throw runtime_error("invalid native prefix");
      if(!prefix.empty())record+=",";
      prefix.push_back({mark,num});
      stem+="m"+to_string(mark)+"-"+to_string(num)+"_";
      record+="["+to_string(mark)+","+to_string(num)+"]";
    }
    record+="]";if(prefix.empty()||prefix.front().first!=19) throw runtime_error("expected native19 as first extra host");
    const string target=out+"/"+stem.substr(0,stem.size()-1)+".json";
    if(filesystem::exists(target))continue;
    SignedInstance v(g,prefix);v.run();
    if(!v.terminals.empty()){
      ostringstream trace;
      auto *saved=cout.rdbuf(trace.rdbuf());v.emit(prefix.back().first,prefix.back().second);cout.rdbuf(saved);
      ofstream f(target+".tmp");f<<"{\"prefix\":"<<record<<",\"contradiction\":"<<trace.str()<<"}\n";
      f.close();filesystem::rename(target+".tmp",target);cout<<"closed "<<record<<endl;continue;
    }
    array<vector<int>,36> possible;array<map<int,string>,36> eliminated;
    array<set<int>,N> requested;
    for(int mark=0;mark<36;mark++)if(!selected.count(mark))for(int row:allowed[mark]){
        const auto& t=g.bank.at({mark,row});auto e=structure(g,v,t,prefix,negative);
        if(!e.empty()){eliminated[mark][row]=e;continue;}
        possible[mark].push_back(row);
        for(auto [d,z]:t)requested[d].insert(z);
    }
    vector<uint8_t> flags=g.flags;
    for(auto [i,q]:v.previous)flags[i/2]=1+(i&1);
    array<map<int,Hit>,N> hits;
    for(int f=0;f<F;f++){
      const auto& pos=v.pos[f];const int off=f*N;
      for(size_t j=1;j<pos.size();j++)for(size_t k=0;k<j;k++){
        int x=pos[j],y=pos[k],a=g.plus(x,g.opp[y]);int d=min(a,g.opp[a]);
        if(requested[d].empty())continue;
        int negxy=g.opp[g.plus(x,y)];
        for(auto it=requested[d].begin();it!=requested[d].end();){
          const int t=*it,z=g.plus(t,negxy);if(flags[off+z]==2){hits[d][t]={off+x,off+y,off+z};it=requested[d].erase(it);}else ++it;}
      }
    }
    array<map<int,Hit>,36> physical;array<vector<int>,36> keep;
    int best=-1;for(int mark=0;mark<36;mark++)if(!selected.count(mark)){
      for(int row:possible[mark]){
        bool good=true;for(auto [d,t]:g.bank.at({mark,row})){
          auto h=hits[d].find(t);if(h!=hits[d].end()){good=false;physical[mark][row]=h->second;break;}}
        if(good)keep[mark].push_back(row);
      }
      if(best<0||keep[mark].size()<keep[best].size())best=mark;
    }
    ofstream f(target+".tmp");f<<"{\"prefix\":"<<record<<",\"required\":"<<best<<",\"native_original\":"<<allowed[best].size()<<",\"counts\":[";
    for(int i=0;i<36;i++){if(i)f<<',';f<<(selected.count(i)?-1:int(keep[i].size()));}
    f<<"],\"remaining\":[";for(size_t j=0;j<keep[best].size();j++){if(j)f<<',';f<<keep[best][j];}
    f<<"],\"structural\":[";bool first=true;for(auto [i,t]:eliminated[best]){
      if(!first)f<<',';first=false;f<<'['<<i<<",\""<<t<<"\"]";}
    f<<"],\"physical\":[";first=true;vector<pair<Step,int>> steps;unordered_map<int,bool> seen;
    for(auto [i,h]:physical[best]){
      if(!first)f<<',';first=false;f<<'['<<i<<','<<h.x<<','<<h.y<<','<<h.z<<']';
      v.explain(SignedInstance::lit(h.x,1),seen,steps);v.explain(SignedInstance::lit(h.y,1),seen,steps);
      v.explain(SignedInstance::lit(h.z,2),seen,steps);
    }
    f<<"],\"prerequisite_steps\":[";
    for(size_t i=0;i<steps.size();i++){if(i)f<<',';auto [q,t]=steps[i];f<<'['<<q.x<<','<<q.y<<','<<q.z<<','<<q.destination<<','<<t<<']';}
    f<<"]}\n";f.close();filesystem::rename(target+".tmp",target);
    cout<<"{\"prefix\":"<<record<<",\"required\":"<<best<<",\"retained\":"<<keep[best].size()<<",\"prerequisite_steps\":"<<steps.size()<<"}\n";cout.flush();
  }
}
