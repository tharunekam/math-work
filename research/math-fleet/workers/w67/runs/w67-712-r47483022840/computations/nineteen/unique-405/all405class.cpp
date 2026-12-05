#define main oldmain
#include "boundary.cpp"
#undef main
#include <string>
#include <tuple>
// Inputs: raw complete 2028*85 H17s, all reported 79-links, the 3685 legacy
// residuals and 881 additional 2-exchange residuals. Outputs explicit labels.
int main(int ac,char**av){
 if(ac!=5)return 1;
 int m=0;for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++){std::array<int,3> t{i,j,k};tri[m]=t;do{id[t[0]][t[1]][t[2]]=m;}while(std::next_permutation(t.begin(),t.end()));m++;}
 std::array<std::array<int,2>,136> pair{};std::array<std::array<int,3>,680> oldtri{};int n2=0,n3=0;
 for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){pair[n2++]={i,j};for(int k=j+1;k<17;k++)oldtri[n3++]={i,j,k};}ck(n2==136&&n3==680);
 std::set<Bytes> known,classes;std::map<Bytes,uint32_t> classes_id;
 for(int f=3;f<=4;f++){std::ifstream in(av[f],std::ios::binary);Bytes b{};while(in.read((char*)b.data(),W))ck(known.insert(canonical(b)).second);ck(in.eof()&&in.gcount()==0);}
 ck(known.size()==3685+881);
 std::ifstream old(av[1],std::ios::binary),link(av[2],std::ios::binary);
 std::vector<Bytes> roster;std::vector<Neigh> oldN;std::array<unsigned char,85> r{};
 while(old.read((char*)r.data(),85)){Bytes b{};Neigh g{};int cnt=0;for(int z=0;z<680;z++)if((r[z/8]>>(z%8))&1){auto[a,c,d]=oldtri[z];flip(b,g,id[a][c][d]);cnt++;}ck(cnt==405);for(int j=0;j<E;j++)if(edge(b,j))ck(!blockers(g,j));roster.push_back(b);oldN.push_back(g);}ck(old.eof()&&old.gcount()==0&&roster.size()==2028);
 std::ofstream maps("all405.vertexmaps",std::ios::binary),unique("all405.classes",std::ios::binary),origins("all405.class-origins",std::ios::binary),newfile("uncovered405.bin",std::ios::binary);
 std::array<unsigned char,19> row{};
 uint64_t labels=0,extendible=0,sat=0,old_sat=0,new_sat=0;int last=-1;std::set<std::array<unsigned char,19>> linkids;
 while(link.read((char*)row.data(),19)){
  int parent=row[0]+256*row[1];ck(parent>=last&&parent<2028);if(parent!=last){linkids.clear();last=parent;}ck(linkids.insert(row).second);
  Bytes b=roster[parent];Neigh adj=oldN[parent];int count=0;
  for(int i=0;i<136;i++)if((row[2+i/8]>>(i%8))&1){auto[u,v]=pair[i];flip(b,adj,id[u][v][17]);count++;}ck(count==79);
  std::array<int,18>d{};for(int e=0;e<E;e++)if(edge(b,e)){ck(!blockers(adj,e));for(int v:tri[e])d[v]++;}ck(d[17]==79&&*std::min_element(d.begin(),d.begin()+17)>=80);
  Bytes rep{};std::array<unsigned char,18> pi{};ck(!canonical_triples(18,b.data(),rep.data(),pi.data()));unsigned used=0;for(auto v:pi){ck(v<18);used|=1u<<v;}ck(__builtin_popcount(used)==18);
  for(int e=0;e<E;e++){auto[i,j,k]=tri[e];ck(edge(b,e)==edge(rep,id[pi[i]][pi[j]][pi[k]]));}
  auto [it,isnew]=classes_id.emplace(rep,classes_id.size());uint32_t rid=it->second;unsigned char ridbytes[]={static_cast<unsigned char>(rid),static_cast<unsigned char>(rid>>8),static_cast<unsigned char>(rid>>16),static_cast<unsigned char>(rid>>24)};maps.write((char*)ridbytes,4);maps.write((char*)pi.data(),18);
  if(isnew){bool add=false;for(int e=0;e<E;e++)if(!edge(b,e)&&!blockers(adj,e)){add=true;break;}unsigned char typ=0;
   if(add)extendible++;else{sat++;if(known.count(rep)){++old_sat;typ=1;}else{++new_sat;typ=2;newfile.write((char*)rep.data(),W);}}
   unique.write((char*)rep.data(),W);origins.write((char*)row.data(),19);origins.write((char*)pi.data(),18);origins.write((char*)&typ,1);
  }
  ++labels;
 }
 ck(link.eof()&&link.gcount()==0);std::cout<<labels<<" "<<classes_id.size()<<" "<<extendible<<" "<<sat<<" "<<old_sat<<" "<<new_sat<<std::endl;
}
