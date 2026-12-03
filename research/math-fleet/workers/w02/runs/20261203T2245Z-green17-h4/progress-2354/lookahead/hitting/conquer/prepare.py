from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s=s.replace('  bool timeout=false;','''  bool timeout=false;
  int cut=0; unsigned count_cubes=0;
  std::ofstream cube_file{"cubes.txt"};
  void save_cube(){
    if(++count_cubes>100000)throw std::length_error("cube cap");
    for(auto l:assumptions)cube_file<<l<<" ";
    for(const auto& f:frames){for(int i=0;i<f.chosen;++i)cube_file<<-(f.opts[i].cell+1)<<" ";cube_file<<f.opts[f.chosen].cell+1<<" ";}
    cube_file<<"0\\n";
  }''')
s=s.replace('    ++calls;\n    if(replay_mode','    ++calls;\n    if(cut&&frames.size()>=cut){save_cube();return false;}\n    if(replay_mode')
s=s.replace('  explicit Search(int sec):max_sec(sec){}','  explicit Search(int sec):max_sec(sec){if(const char* v=std::getenv("H4_CUT_DEPTH"))cut=std::stoi(v);}')
s=s.replace('std::cout<<(sat?"SAT":timeout?"UNKNOWN":"UNSAT")', 'std::cout<<(count_cubes?"COVER_EXPORTED":sat?"SAT":timeout?"UNKNOWN":"UNSAT")')
(p/'cuber.cpp').write_text(s)
