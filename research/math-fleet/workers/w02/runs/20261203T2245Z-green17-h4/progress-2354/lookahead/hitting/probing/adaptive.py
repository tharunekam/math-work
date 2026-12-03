from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s=s.replace('  bool timeout=false;','  bool timeout=false;\n  int reselect=0;')
s=s.replace('  explicit Search(int sec):max_sec(sec){}','  explicit Search(int sec):max_sec(sec){if(const char* v=std::getenv("H4_RESELECT"))reselect=std::stoi(v);}')
s=s.replace('      s.free.drop(o.cell);\n    }\n    return false;', '''      s.free.drop(o.cell);
      if(reselect && num>=reselect && num<int(opts.size()))return dfs(s);
    }
    return false;''')
(p/'adaptive.cpp').write_text(s)
