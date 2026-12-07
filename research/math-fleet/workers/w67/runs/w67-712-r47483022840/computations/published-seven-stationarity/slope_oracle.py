"""Instrument the published verifier to retain maxima at each stationarity slope."""
def slope_oracle(source):
    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("Unexpected oracle template near " + old)
        source = source.replace(old, new)
    source = "#include <map>\n" + source
    replace("struct ThreadBest{", """
struct SlopeRow {
  __int128 maximum = -((__int128)1<<120);
  uint64_t mask=0, count=0, ties=0;
  void visit(__int128 n, uint64_t m) {
    ++count;
    if(n>maximum) {maximum=n; mask=m; ties=1;}
    else if(n==maximum) {++ties; mask=std::min(mask,m);}
  }
};
struct ThreadBest{""")
    replace("vector<ThreadBest> best(nth);", """
vector<ThreadBest> best(nth);
vector<std::map<int,SlopeRow>> slope_rows(nth);
array<uint64_t,7> vertex_mask{};
array<array<uint64_t,7>,7> pair_mask{};
for(size_t k=0;k<t7.size();++k) {
  for(int i:t7[k]) vertex_mask[i]|=1ULL<<k;
  for(int i:t7[k]) for(int j:t7[k]) if(i<j) pair_mask[i][j]|=1ULL<<k;
}""")
    replace("   best[tid].count++;", """
   auto pairs_of=[](int n) {return n*(n-1)/2;};
   int p2=0, vertex_pairs=0;
   for(int i=0;i<7;i++) {
     vertex_pairs+=pairs_of(__builtin_popcountll(m7 & vertex_mask[i]));
     for(int j=i+1;j<7;j++) p2+=pairs_of(__builtin_popcountll(m7 & pair_mask[i][j]));
   }
   int p1=vertex_pairs-2*p2, p0=pairs_of(__builtin_popcountll(m7))-p1-p2;
   slope_rows[tid][24*(9*p0-2*p1)].visit(num,m7);
   best[tid].count++;""")
    replace(" ThreadBest ans;", r"""
 std::map<int,SlopeRow> combined;
 for(const auto &table:slope_rows) for(const auto &[s,v]:table) {
   auto &w=combined[s]; w.count+=v.count;
   if(v.maximum>w.maximum){w.maximum=v.maximum;w.ties=v.ties;w.mask=v.mask;}
   else if(v.maximum==w.maximum){w.ties+=v.ties;w.mask=std::min(w.mask,v.mask);}
 }
 std::ofstream slopes(std::string(argv[4])+".slopes");
 for(const auto &[s,w]:combined)
   slopes<<s<<" "<<i128str(w.maximum)<<" "<<w.mask<<" "<<w.count<<" "<<w.ties<<"\n";
 slopes.close(); if(!slopes)return 5;
 ThreadBest ans;""")
    return source
