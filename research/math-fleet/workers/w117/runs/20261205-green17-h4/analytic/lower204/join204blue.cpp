#include <cstdio>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <cstdint>
using M=__uint128_t;
struct P {M pos,low,high;std::vector<uint64_t> hitL,hitR;std::vector<int> idx;};
int main(){
 std::vector<std::pair<M,M>> rows;
 for(int d=1;16*d<204;++d)for(int a=0;a<102&&a+16*d<204;++a)if(a+16*d>=102){
  M l=0,r=0;for(int j=0;j<17;j++){int z=a+j*d;if(z<102)l|=M(1)<<z;else r|=M(1)<<(z-102);}
  rows.emplace_back(l,r);
 }
 std::ifstream in("exact102-halfjoin.txt");std::string s;std::vector<P> ps;
 while(std::getline(in,s)){P p{};std::istringstream is(s);int x;while(is>>x){p.pos|=M(1)<<x;p.idx.push_back(x);}
 for(int a:p.idx)for(int b:p.idx)if(a<b){int t=2*b-a-102;if(t>=0)p.high|=M(1)<<t;t=102+2*a-b;if(t<102)p.low|=M(1)<<t;}
 p.hitL.resize((rows.size()+63)/64);p.hitR.resize(p.hitL.size());
 for(size_t i=0;i<rows.size();++i){uint64_t mask=uint64_t(1)<<(i%64);if(!(p.pos&rows[i].first))p.hitL[i/64]|=mask;if(!(p.pos&rows[i].second))p.hitR[i/64]|=mask;}
 ps.push_back(std::move(p));}
 FILE* f=fopen("exact204-16.txt","w");int n=0,compatible=0,blue_compatible=0;
 for(auto& a:ps)for(auto& b:ps){bool redok=!((a.high&b.pos)||(a.pos&b.low));if(redok)++compatible;
bool ok=true;for(size_t i=0;i<a.hitL.size();i++)if(a.hitL[i]&b.hitR[i]){ok=false;break;}if(!ok)continue;++blue_compatible;if(!redok)continue;
 ++n;for(int x:a.idx)fprintf(f,"%d ",x);for(int x:b.idx)fprintf(f,"%d ",102+x);fputc('\n',f);}
 fclose(f);printf("pairs %zu red-compatible %d 17AP-crossing rows %zu passing pairs %d\n",ps.size()*ps.size(),compatible,rows.size(),n);printf("blue-compatible pairs %d\n",blue_compatible);
}
