#define main sampler_main
#include "quotients.cpp"
#undef main
#include <fstream>
#include <sstream>
int main(int argc,char**argv){
 if(argc!=2)return 1;ifstream f(argv[1]);string line;
 set<Row> uniq;int families=0;
 while(getline(f,line)){
  if(line.find("UNBLOCKED NONE")!=string::npos)families++;
  if(line.rfind("B ",0))continue;
  istringstream in(line.substr(2));Row r{};for(int&z:r)in>>z;uniq.insert(r);
 }
 int calls=0,old=0,invalid=0,biggest=0;
 for(auto r:uniq){
  Sample s;s.d=vector<int>(r.begin(),r.end());
  if(!diss(s.d)){invalid++;continue;}
  biggest=max(biggest,r.back());
  if(r.back()<=63){old++;continue;}
  calls++;if(s.run()){cout<<"HIT ";for(int z:s.witness)cout<<z<<" ";cout<<endl;return 0;}
 }
 cout<<"unique_bases="<<uniq.size()<<" basis_dependent="<<invalid<<" prior_max63="<<old<<" largest_basis_entry="<<biggest<<" extensions_tested="<<calls<<" positive_dimensional_candidates="<<families<<" hit=0"<<endl;
 return 0;
}
