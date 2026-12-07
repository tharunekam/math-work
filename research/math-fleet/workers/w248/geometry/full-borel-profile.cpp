#define W248_BOREL_LIBRARY
#include "borel-chart-census.cpp"
#include <memory>
#include <sstream>
template<typename T> void array_json(const std::vector<T>& a){
 std::cout<<"[";for(std::size_t i=0;i<a.size();i++){if(i)std::cout<<",";std::cout<<a[i];}std::cout<<"]";
}
int main(int argc,char** argv){
 if(argc<3){std::cerr<<"usage: complete-profile n outer-certs < signed-coefficients.csv\n";return 2;}
 const int n=std::stoi(argv[1]),outer=std::stoi(argv[2]);
 std::string raw;std::getline(std::cin,raw);std::replace(raw.begin(),raw.end(),',',' ');std::istringstream in(raw);
 std::vector<std::uint64_t> H;std::uint64_t v;while(in>>v)H.push_back(v);
 const int D=int(H.size())-1,m=std::max_element(H.begin(),H.end())-H.begin(),boundary=D-outer,initial=boundary-int(m<boundary);
 if(initial<=0||boundary>D||boundary<1)throw std::runtime_error("invalid profile/cutoff");
 std::vector<std::uint64_t> need(initial+1),lower(initial+1),pure(initial+1);
 for(int j=1;j<=initial;j++)need[j]=std::max(j<=m?H[j-1]:0,j>=m&&j<boundary?H[j+1]:0);
 int cut=initial,cnt=0;auto oracle=std::make_unique<Oracle>(n,cut);std::set<int> seen;
 std::cout<<"{\"n\":"<<n<<",\"D\":"<<D<<",\"mode\":"<<m<<",\"outerAlready\":"<<outer<<",\"initial\":"<<initial<<",\"charts\":[";
 auto accept=[&](const Mat& A){
  const int id=oracle->line(A[0],A[2]),op=oracle->line(A[0],-A[2]);
  if(seen.count(id))return;if(seen.count(op))throw std::runtime_error("overlap");seen.insert(id);seen.insert(op);
  const int orbit=id==op?1:2;std::vector<int> hist,part;
  const auto out=oracle->counts(A,&hist,&part);
  for(int j=0;j<=cut;j++){lower[j]+=2*orbit*hist[j]+part[j];pure[j]+=part[j];}
  if(cnt++)std::cout<<",";std::cout<<"["<<A[0]<<","<<A[2]<<","<<cut<<","<<orbit<<","<<out[0]<<",";array_json(hist);std::cout<<"]";
  int fresh=cut;while(fresh>0&&lower[fresh]>=need[fresh])fresh--;
  if(fresh!=cut){cut=fresh;if(cut)oracle=std::make_unique<Oracle>(n,cut);}
 };
 for(const Mat& A:directions(10)){if(!cut)break;accept(A);}
 if(cut){
  std::vector<Mat> queue={{1,0,0,1}};std::set<int> generated={oracle->line(1,0)};
  for(std::size_t i=0;i<queue.size()&&cut;i++){
   const auto v=queue[i];accept(v);if(!cut)break;const auto [a,b,c,d]=v;
   for(Mat B:{Mat{-c,-d,a,b},Mat{a+c,b+d,c,d},Mat{a-c,b-d,c,d}}){
    for(int& t:B)t=(t%n+n)%n;
    if(generated.insert(oracle->line(B[0],B[2])).second)queue.push_back(B);
   }
  }
 }
 if(cut)throw std::runtime_error("true rank comparison failed at "+std::to_string(cut));
 std::cout<<"],\"need\":";array_json(need);std::cout<<",\"lower\":";array_json(lower);std::cout<<",\"pure\":";array_json(pure);std::cout<<"}\n";
}
