// Complement the complete 12-red half catalogues using exactly the original 278-colouring rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Word = std::uint64_t;
using Local = std::array<Word,3>;
using Tuple = std::array<int,12>;
struct Row { Local ev{}, od{}; };
void set(Local& mask,int i){mask[i/64]|=Word(1)<<(i%64);}
bool has(const Local& mask,int i){return (mask[i/64]>>(i%64))&1;}
bool intersects(const Local& a,const Local& b){return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2]))!=0;}
void insist(bool ok,const char* problem){if(!ok)throw std::runtime_error(problem);}
struct Candidate { Tuple pos;Local cells{}, forbidden_even{},forbidden_odd{}; std::vector<Word> missedEven,missedOdd; bool endpointFree=true; };
int main(int argc,char** argv){
 if(argc!=2)return 2;
 std::vector<Row> rows;
 for(int d=1;d*16<278;d+=2)for(int a=0;a+16*d<278;a++){
  Row r;for(int j=0;j<17;j++){int p=a+j*d;if(p%2)set(r.od,p/2);else set(r.ev,p/2);}rows.push_back(r);
 }
 std::ifstream f(argv[1]);insist(bool(f),"catalogue open");std::string line;std::vector<Candidate> cs;
 size_t rowWords=(rows.size()+63)/64;
 while(std::getline(f,line)){
  std::istringstream in(line);Candidate c;c.missedEven.resize(rowWords);c.missedOdd.resize(rowWords);
  for(int& p:c.pos){insist(bool(in>>p)&&p>=0&&p<138,"ordered twelve original sites, blue last");set(c.cells,p);}
  int extra;insist(!(in>>extra)&&std::is_sorted(c.pos.begin(),c.pos.end())&&(cs.empty()||cs.back().pos<c.pos),"complete sorted input");
  for(int i=0;i<12;i++){
   int p=c.pos[i];if(2*p>=139&&has(c.cells,2*p-139))c.endpointFree=false;
   for(int j=0;j<i;j++){
    int v=p+c.pos[j];if(v%2){set(c.forbidden_even,(v+1)/2);set(c.forbidden_odd,(v-1)/2);}
   }
  }
  for(size_t j=0;j<rows.size();j++){
   if(!intersects(c.cells,rows[j].ev))c.missedEven[j/64]|=Word(1)<<(j%64);
   if(!intersects(c.cells,rows[j].od))c.missedOdd[j/64]|=Word(1)<<(j%64);
  }
  cs.push_back(std::move(c));
 }
 size_t models=cs.size(),words=(models+63)/64;
 std::vector<std::vector<Word>> badE(139,std::vector<Word>(words)),redO(139,std::vector<Word>(words));
 std::vector<std::vector<Word>> noOdd(rows.size(),std::vector<Word>(words));std::vector<int> pop(rows.size());
 for(size_t j=0;j<models;j++){auto& c=cs[j];Word b=Word(1)<<(j%64);for(int p=0;p<139;p++){if(has(c.forbidden_even,p))badE[p][j/64]|=b;if(has(c.cells,p))redO[p][j/64]|=b;}
  for(size_t a=0;a<rows.size();a++)if((c.missedOdd[a/64]>>(a%64))&1){noOdd[a][j/64]|=b;pop[a]++;}}
 std::vector<int> order(rows.size());for(size_t i=0;i<rows.size();i++)order[i]=i;std::sort(order.begin(),order.end(),[&](int a,int b){return pop[a]>pop[b];});
 std::uint64_t considered=0,pairChecks=0,solutions=0;unsigned samples=0;
 for(auto& e:cs){
  if(!e.endpointFree)continue;considered++;
  std::vector<Word> work(words,~Word(0));if(words&&models%64)work.back()=(Word(1)<<(models%64))-1;
  auto erase=[&](const std::vector<Word>& exclude){for(size_t i=0;i<words;i++)work[i]&=~exclude[i];};
  for(int p:e.pos){erase(badE[p]);if(p%2==0)erase(redO[(p+138)/2]);}
  for(int p=0;p<139;p++)if(has(e.forbidden_odd,p))erase(redO[p]);
  size_t filtered=0;
  for(int a:order){if((e.missedEven[a/64]>>(a%64))&1){erase(noOdd[a]);if(++filtered==25)break;}}
  for(size_t n=0;n<words;n++){Word word=work[n];while(word){int bit=std::countr_zero(word);word&=word-1;auto& o=cs[n*64+bit];pairChecks++;
   bool valid=true;for(size_t q=0;q<rowWords;q++)if(e.missedEven[q]&o.missedOdd[q]){valid=false;break;}
   if(!valid)continue;
   for(int a=0;a<278;a++)for(int d=1;a+2*d<278;d++){
    auto red=[&](int k){return k%2?has(o.cells,k/2):has(e.cells,k/2);};
    insist(!(red(a)&&red(a+d)&&red(a+2*d)),"actual red progression");
    if(a+16*d<278){bool hit=false;for(int j=0;j<17;j++)hit|=red(a+j*d);insist(hit,"actual blue progression");}
   }
   for(int d=1;d<=139;d++){int a=278-2*d,b=278-d;insist(!(has(e.cells,a/2)&&(b%2?has(o.cells,b/2):has(e.cells,b/2))),"canonical endpoint pair");}
   solutions++;if(samples++<5){std::cout<<"countermodel";for(int i=0;i<278;i++)if(i%2?has(o.cells,i/2):has(e.cells,i/2))std::cout<<' '<<i;std::cout<<'\n';}
  }}
 }
 std::cout<<"catalogue="<<models<<" even_no_endpoint="<<considered<<" odd_step_blue_rows="<<rows.size()<<" pair_tests_after_filters="<<pairChecks<<" canonical_countermodels="<<solutions<<"\n";
}