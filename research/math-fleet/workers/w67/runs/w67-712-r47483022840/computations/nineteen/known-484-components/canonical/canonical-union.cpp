#define main oldmain
#include "boundary.cpp"
#undef main
int main(int ac,char** av){
 if(ac!=6)return 1;int m=0;for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++){
  std::array<int,3> t{i,j,k};tri[m]=t;do{id[t[0]][t[1]][t[2]]=m;}while(std::next_permutation(t.begin(),t.end()));m++;}
 std::ofstream out(av[4],std::ios::binary),maps(av[5],std::ios::binary);std::set<Bytes> seen;
 for(int f=1;f<=3;f++){std::ifstream in(av[f],std::ios::binary);Bytes b{};unsigned rows=0;
  while(in.read((char*)b.data(),W)){Bytes rep{};std::array<unsigned char,18> pi{};
   ck(!canonical_triples(18,b.data(),rep.data(),pi.data()));unsigned used=0;for(auto x:pi){ck(x<18);used|=1u<<x;}ck(__builtin_popcount(used)==18);
   ck(seen.insert(rep).second);for(int t=0;t<E;t++){auto[a,v,c]=tri[t];ck(edge(b,t)==edge(rep,id[pi[a]][pi[v]][pi[c]]));}
   out.write((const char*)rep.data(),W);maps.write((const char*)pi.data(),18);++rows;
  }
  ck(in.eof()&&in.gcount()==0);std::cout<<f<<" "<<rows<<" "<<seen.size()<<std::endl;
 }
 ck(seen.size()==98757);return !(out&&maps);
}
