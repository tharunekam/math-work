from pathlib import Path
s=Path('hitting.cpp').read_text()
s=s.replace('class Search {','''std::ofstream proof("hitting-certificate.bin",std::ios::binary);
unsigned proof_words=0;
void write_step(int edge) {
  if(++proof_words>250000) throw std::length_error("bounded proof output exceeded");
  if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");
  unsigned id=edge+1;
  proof.put(char(id&255));proof.put(char(id>>8));
}
class Search {''')
s=s.replace('      edge=minimum(s,size);','      edge=minimum(s,size);write_step(edge);')
s=s.replace('return l.score!=r.score ? l.score>r.score:l.cell<r.cell;', 'return l.cell<r.cell;')
Path('hitting_tree.cpp').write_text(s)
