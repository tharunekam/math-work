from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'hitting.cpp').read_text()
s='#include <immintrin.h>\n'+s
s=s.replace('  std::vector<Cells> edges;','''  std::vector<Cells> edges;
  alignas(64) Word columns[VW][EW*64]{};''')
a=s.index('    int selected=-1; size=N+1;')
b=s.index('    return selected;',a)
s=s[:a]+'''    int selected=-1;size=N+1;
    const int groups=(edges.size()+7)/8;
    __m512i f[VW];
    for(int i=0;i<VW;++i)f[i]=_mm512_set1_epi64(s.free.a[i]);
    for(int g=0;g<groups;++g) {
      const __mmask8 active=(s.needed.a[g/8]>>(8*(g%8)))&255;
      if(!active)continue;
      __m512i counts=_mm512_setzero_si512();
      for(int j=0;j<VW;++j){
        const __m512i cells=_mm512_load_si512(&columns[j][8*g]);
        counts=_mm512_add_epi64(counts,_mm512_popcnt_epi64(_mm512_and_si512(cells,f[j])));
      }
      const __mmask8 better=_mm512_mask_cmplt_epu64_mask(active,counts,_mm512_set1_epi64(size));
      if(!better)continue;
      const int m=_mm512_mask_reduce_min_epu64(better,counts);
      const __mmask8 same=_mm512_mask_cmpeq_epu64_mask(better,counts,_mm512_set1_epi64(m));
      selected=8*g+std::countr_zero((unsigned)same);size=m;
      if(!size)return selected;
    }
'''+s[b:]
a='    if(read!=declared)throw std::runtime_error("clause count");'
s=s.replace(a,a+'\n    for(size_t e=0;e<edges.size();++e)for(int k=0;k<VW;++k)columns[k][e]=edges[e].a[k];')
(p/'simd.cpp').write_text(s)
