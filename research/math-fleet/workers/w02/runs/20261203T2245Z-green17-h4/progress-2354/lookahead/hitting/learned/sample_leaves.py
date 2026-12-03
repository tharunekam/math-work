from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s=s.replace('  bool timeout=false;','''  bool timeout=false;
  std::ofstream leaf_file{"leaves.txt"};
  unsigned leaf_samples=0;
  void offer_leaf(int edge,const State& s){
    if(killed%19 || leaf_samples>=20000)return;
    ++leaf_samples;leaf_file << edge;
    s.red.each([&](int i){leaf_file<<" "<<i+1;});
    leaf_file<<"\\n";
  }''')
s=s.replace('if (!size) {++killed;return false;}','if (!size) {++killed;offer_leaf(edge,s);return false;}')
(p/'sampler.cpp').write_text(s)
