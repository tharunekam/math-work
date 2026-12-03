from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'hitting_probe.cpp').read_text()
s=s.replace('  int probe_steps=0;','  int probe_steps=0;\n  int fast_min=0;')
s=s.replace('if(!nb)return id;', 'if(!nb||(nb==1&&fast_min==1))return id;')
s=s.replace('      edge=minimum(s,size);','''      if(fast_min==2){
        const int force=critical(s);
        if(force==-1){++killed;return false;}
        if(force>=0){if(!place(s,force)){++killed;return false;}++units;continue;}
      }
      edge=minimum(s,size);''')
s=s.replace('    if(const char* p=std::getenv("H4_MAX_PROBE_STEPS"))probe_steps=std::stoi(p);','    if(const char* p=std::getenv("H4_MAX_PROBE_STEPS"))probe_steps=std::stoi(p);\n    if(const char* p=std::getenv("H4_QUICK_MIN"))fast_min=std::stoi(p);')
(p/'hitting_tuned.cpp').write_text(s)
