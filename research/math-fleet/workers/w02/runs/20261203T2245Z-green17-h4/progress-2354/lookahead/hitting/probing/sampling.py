from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'hitting_edge.cpp').read_text()
s=s.replace('public:\n  explicit Search','''  long double sample_node(State s,std::mt19937_64& random) {
    int edge,size;
    for(;;) {
      edge=minimum(s,size);
      if(edge<0||size==0)return 1.0L;
      if(size!=1)break;
      int cand=-1;edges[edge].each([&](int v){if(s.free.has(v))cand=v;});
      if(!place(s,cand))return 1.0L;
    }
    std::vector<Option> opts;
    edges[edge].each([&](int v){if(!s.free.has(v))return;int k=0;
      for(int w=0;w<EW;++w)k+=std::popcount(contains[v].a[w]&s.needed.a[w]);
      opts.push_back({v,k});});
    std::sort(opts.begin(),opts.end(),[](auto l,auto r){return l.score!=r.score?l.score>r.score:l.cell<r.cell;});
    int chosen=std::uniform_int_distribution<int>(0,size-1)(random);
    for(int j=0;j<chosen;++j)s.free.drop(opts[j].cell);
    if(!place(s,opts[chosen].cell))return 1.0L;
    return 1.0L+size*sample_node(s,random);
  }
public:
  explicit Search''')
s=s.replace('    bool sat=dfs(s);report();', '''    if(const char* samples=std::getenv("H4_SAMPLE_PATHS")){
      std::mt19937_64 random(60923452773);
      for(int j=0;j<std::stoi(samples);++j)std::cout<<sample_node(s,random)<<"\\n";
      return 0;
    }
    bool sat=dfs(s);report();''')
(p/'sampling.cpp').write_text(s)
