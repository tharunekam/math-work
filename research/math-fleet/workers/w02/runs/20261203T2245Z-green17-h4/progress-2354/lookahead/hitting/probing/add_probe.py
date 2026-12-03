from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s=s.replace('  bool timeout=false;','''  bool timeout=false;
  unsigned long long attempted_probes=0,failed_probes=0,probe_units=0;
  int probe_steps=0;
  // Find an uncovered positive clause with zero or one available cell. Clauses with
  // two candidates are skipped as soon as two bits are seen.
  int critical(const State& s)const {
    for(int w=0;w<EW;++w)for(Word es=s.needed.a[w];es;es&=es-1){
      int id=64*w+std::countr_zero(es);
      const auto& e=edges[id];int first=-1;bool multiple=false;
      for(int j=0;j<VW;++j){
        Word z=e.a[j]&s.free.a[j];if(!z)continue;
        if(first>=0||(z&(z-1))){multiple=true;break;}
        first=64*j+std::countr_zero(z);
      }
      if(!multiple)return first; // -1 for a completely blocked edge
    }
    return -2; // No forced or blocked edge
  }
  bool failed_probe(const State& s,int v){
    ++attempted_probes;State trial=s;
    if(!place(trial,v))return true;
    for(int i=0;i<probe_steps;++i) {
      int forced=critical(trial);
      if(forced==-1)return true;
      if(forced==-2)return false;
      ++probe_units;if(!place(trial,forced))return true;
    }
    return false; // The bounded check did not establish failure.
  }''')
s=s.replace('    if((calls%1024==0)', '    if((calls%256==0)')
s=s.replace('      if (size!=1) break;', '''      if (size!=1) {
        bool changed=false;
        if(probe_steps)edges[edge].each([&](int v){
          if(s.free.has(v)&&failed_probe(s,v)){
            s.free.drop(v);++failed_probes;changed=true;
          }
        });
        if(changed)continue;
        break;
      }''')
s=s.replace('<<units<<" motif_exclusions "', '<<units<<" probes "<<attempted_probes<<" failed_probes "<<failed_probes<<" probe_units "<<probe_units<<" motif_exclusions "')
s=s.replace('  explicit Search(int sec):max_sec(sec){}','''  explicit Search(int sec):max_sec(sec){
    if(const char* p=std::getenv("H4_MAX_PROBE_STEPS"))probe_steps=std::stoi(p);
  }''')
(p/'hitting_probe.cpp').write_text(s)
