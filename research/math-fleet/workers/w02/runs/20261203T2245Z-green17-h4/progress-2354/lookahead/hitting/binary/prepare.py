from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'simd/simd.cpp').read_text()
s=s.replace('  bool timeout=false;','''  bool timeout=false;
  int min_binary=0;
  unsigned long long binary_checks=0, binary_exclusions=0;
  // On up to 64 participating free vertices, x incompatible with a and the
  // tight edge (a OR b) entails x -> b. Compute reachability among red literals.
  bool binary_prune(State& s) {
    std::array<int,N> lookup;lookup.fill(-1);
    std::array<int,64> cells; std::array<Word,64> pos{},neg{},closure{};
    int count=0,rows=0;
    for(int w=0;w<EW;++w)for(Word es=s.needed.a[w];es;es&=es-1) {
      int e=64*w+std::countr_zero(es), a=-1,b=-1;
      bool larger=false;
      for(int k=0;k<VW && !larger;++k) {
        Word live=edges[e].a[k]&s.free.a[k];
        while(live){int v=64*k+std::countr_zero(live);live&=live-1;
          if(a<0)a=v;else if(b<0)b=v;else{larger=true;break;}}
      }
      if(larger||b<0)continue;
      if(lookup[a]<0){if(count==64)return false;cells[count]=a;lookup[a]=count++;}
      if(lookup[b]<0){if(count==64)return false;cells[count]=b;lookup[b]=count++;}
      int i=lookup[a],j=lookup[b];
      pos[i]|=Word(1)<<j;pos[j]|=Word(1)<<i;++rows;
    }
    if(rows<min_binary)return false;
    ++binary_checks;
    for(int i=0;i<count;++i) {
      int x=cells[i];
      auto add=[&](int y){int j=lookup[y];if(j>=0)neg[i]|=Word(1)<<j;};
      bad_pair[x].each(add);
      s.red.each([&](int a){for(int y:bad_third[x][a])add(y);});
    }
    for(int i=0;i<count;++i){
      Word reach=Word(1)<<i;
      for(Word g=neg[i];g;g&=g-1)reach|=pos[std::countr_zero(g)];
      closure[i]=reach;
    }
    for(int k=0;k<count;++k)for(int i=0;i<count;++i)if(closure[i]&(Word(1)<<k))closure[i]|=closure[k];
    bool changed=false;
    for(int i=0;i<count;++i)for(Word z=closure[i];z;z&=z-1){
      if(neg[std::countr_zero(z)]&closure[i]){s.free.drop(cells[i]);++binary_exclusions;changed=true;break;}
    }
    return changed;
  }''')
s=s.replace('      if (size!=1) break;','''      if (size!=1) {
        if(size==2 && min_binary && binary_prune(s))continue;
        break;
      }''')
s=s.replace('<<units<<" motif_exclusions "', '<<units<<" binary_checks "<<binary_checks<<" binary_exclusions "<<binary_exclusions<<" motif_exclusions "')
s=s.replace('  explicit Search(int sec):max_sec(sec){}','  explicit Search(int sec):max_sec(sec){if(const char* v=std::getenv("H4_MIN_BINARY_ROWS"))min_binary=std::stoi(v);}')
(p/'binary.cpp').write_text(s)
