// All-pairs D1 census for the 25 standard n=26 Frobenius representatives.
// Build with the pinned audited full26-probe.cpp in this directory.
// Usage: full26-positives full26-positive-reps.tsv primary|independent benchmark|all soft_wall_seconds
// Benchmark selects indices 0,12,24: Gold, Kasami, inverse. Production selects all 25.
// External timeout is required for a hard deadline; internal checks are between exponents.
#define main full26_negative_main
#include "full26-probe.cpp"
#undef main
#include <map>
#include <memory>
#include <sstream>
struct Known{U d;std::string name;};
std::vector<Known> read_known(const char* path){
 std::ifstream is(path);if(!is)throw std::runtime_error("missing known list");std::vector<Known> result;std::string line;
 while(std::getline(is,line)){auto pos=line.find('\t');if(pos==std::string::npos)throw std::runtime_error("malformed known list");
  U d=parse(line.substr(0,pos));if(d==0||d>=M||std::gcd(d,M)!=1||(!result.empty()&&d<=result.back().d))throw std::runtime_error("bad known exponent");
  for(U k=1;k<n;k++)if(left(d,k)<d)throw std::runtime_error("not Frobenius minimum");
  result.push_back({d,line.substr(pos+1)});}
 if(result.size()!=25||result.front().d!=5||result.back().d!=33554431u)throw std::runtime_error("expected 25 known orbits");
 return result;
}
struct Census{
 std::vector<U> counts;U maximum=0,first_four_output=0,second_four_pair=N;std::uint64_t inputs=0;
 Census():counts(N,0){}
 void put(U b,U x){
  if(b>=N||x>=N||(x&1))throw std::runtime_error("bad output/input pair");
  U &v=counts[b];if(v>=N/2)throw std::runtime_error("pair-counter bound exceeded");++v;++inputs;
  if(v>maximum)maximum=v;
  if(v==2&&second_four_pair==N){first_four_output=b;second_four_pair=x;}
 }
};
U reverse27(U x){U r=0;for(U i=0;i<27;i++){r=(r<<1)|(x&1);x>>=1;}return r;}
struct IndependentField{
 // Different polynomial basis. No discrete-log table or input-to-log conversion:
 // visit every nonzero x by x<-X*x, and build x^d from a modular-exponent recurrence.
 U p;std::vector<U> exps,powers;
 explicit IndependentField(U poly):p(poly),exps(M),powers(N,0){U x=1;for(U e=0;e<M;e++){exps[e]=x;x=xtime(x);}if(x!=1)throw std::runtime_error("generator cycle failed");}
 U xtime(U x)const{U carry=x>>(n-1);return ((x<<1)&M)^(carry?(p&M):0);}
 void fill(U d){U x=1,e=0;powers[0]=0;for(U j=0;j<M;j++){
   powers[x]=exps[e];x=xtime(x);e+=d;if(e>=M)e-=M;
  }if(e||x!=1)throw std::runtime_error("bad recurrence closure");
 }
 U deriv(U x)const{return powers[x]^powers[x^1u];}
};
int main(int argc,char**argv)try{
 if(argc!=5)throw std::runtime_error("usage: known.tsv primary|independent benchmark|all soft_wall_seconds");
 auto list=read_known(argv[1]);std::string mode=argv[2],scope=argv[3];U wall=parse(argv[4]);
 if((mode!="primary"&&mode!="independent")||(scope!="benchmark"&&scope!="all")||wall<1||wall>3600)throw std::runtime_error("bad bounds/options");
 std::vector<U> idx;if(scope=="benchmark")idx={0,12,24};else for(U i=0;i<25;i++)idx.push_back(i);
 auto start=Clock::now();auto secs=[&](){return std::chrono::duration<double>(Clock::now()-start).count();};
 U p=mode=="primary"?67108935u:reverse27(67108935u);RefField rf(p);if(!rf.primitive())throw std::runtime_error("field polynomial is not primitive");
 std::unique_ptr<Field> fast;std::unique_ptr<IndependentField> independent;
 if(mode=="primary")fast=std::make_unique<Field>(rf);else independent=std::make_unique<IndependentField>(p);
 std::cout<<"# schema\tA401119-positive26-v1\n# mode\t"<<mode<<"\n# scope\t"<<scope<<"\n# poly_decimal\t"<<p<<"\n# generator\t2\n# soft_seconds\t"<<wall<<"\n# setup_seconds\t"<<secs()<<"\n";
 std::cout<<"index\texponent\tpairs\toutput_count\tmax_pairs\tomega0\tomega2\tomega4\tother_outputs\tfour_output\tpair_x\tpair_y\tfull_pair_histogram\tseconds\n";
 U done=0;
 for(U i:idx){
  if(secs()>=wall)break;
  const U d=list[i].d;auto then=Clock::now();Census census;
  if(mode=="independent")independent->fill(d);
  auto derivative=[&](U x){if(mode=="independent")return independent->deriv(x);return x==0?1u:fast->derivative(fast->log[x],fast->log[x^1u],d);};
  // Exact canonical pairs: the polynomial basis makes x+1 == x XOR 1.
  for(U x=0;x<N;x+=2)census.put(derivative(x),x);
  std::map<U,std::uint64_t> hist;for(U c:census.counts)++hist[c];
  std::uint64_t outSum=0,pairSum=0;for(auto kv:hist){outSum+=kv.second;pairSum+=std::uint64_t(kv.first)*kv.second;}
  if(outSum!=N||pairSum!=N/2||census.inputs!=N/2||census.counts[0]!=0)throw std::runtime_error("permutation/histogram invariant failed");
  U first=N,second=census.second_four_pair,b=census.first_four_output;
  if(second!=N){for(U x=0;x<second;x+=2)if(derivative(x)==b){first=x;break;}
   if(first==N||first==second||((rf.pow(first,d)^rf.pow(first^1,d))!=b)||((rf.pow(second,d)^rf.pow(second^1,d))!=b))throw std::runtime_error("four-input witness failed reference arithmetic");}
  std::ostringstream hs;bool comma=false;for(auto kv:hist){if(comma)hs<<',';comma=true;hs<<kv.first<<':'<<kv.second;}
  auto elapsed=std::chrono::duration<double>(Clock::now()-then).count();done++;
  std::cout<<i<<'\t'<<d<<'\t'<<pairSum<<'\t'<<outSum<<'\t'<<census.maximum<<'\t'<<hist[0]<<'\t'<<hist[1]<<'\t'<<hist[2]<<'\t'<<(N-hist[0]-hist[1]-hist[2])<<'\t'<<b<<'\t'<<first<<'\t'<<second<<'\t'<<hs.str()<<'\t'<<elapsed<<'\n'<<std::flush;
 }
 std::cout<<"# scheduled\t"<<idx.size()<<"\n# processed\t"<<done<<"\n# unprocessed\t"<<idx.size()-done<<"\n# elapsed_seconds\t"<<secs()<<"\n";return done==idx.size()?0:3;
}catch(const std::exception&x){std::cerr<<"error: "<<x.what()<<'\n';return 2;}
