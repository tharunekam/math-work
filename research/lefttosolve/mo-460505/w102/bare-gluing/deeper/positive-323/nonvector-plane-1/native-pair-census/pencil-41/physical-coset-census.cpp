#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
using namespace std;
constexpr int n=2187;
static int16_t addition[n][n],opposite[n],axis[n];
struct Incident {uint16_t f,x,y;};
using Template=array<uint8_t,13>;
int main(int argc,char**argv){
 if(argc!=4){cerr<<"usage: verify projection-directory groups.bin output-directory\n";return 2;}
 const string dir=argv[1],out=argv[3];const size_t bytes=3481ULL*n*sizeof(uint32_t);
 int fd=open(argv[2],O_RDONLY);if(fd<0||lseek(fd,0,SEEK_END)!=off_t(bytes))throw runtime_error("wrong label file size");
 auto labels=static_cast<const uint32_t*>(mmap(nullptr,bytes,PROT_READ,MAP_PRIVATE,fd,0));if(labels==MAP_FAILED)throw runtime_error("label map failed");
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)addition[x][y]=3*addition[x/3][y/3]+(x+y)%3;
 vector<int> localAxes;for(int x=0;x<n;x++){opposite[x]=addition[x][x];axis[x]=min(x,int(opposite[x]));if(x>0&&x<27&&x==axis[x])localAxes.push_back(x);}
 vector<vector<Incident>> incidence(n);ifstream fragments(dir+"/fragments.txt");int ix,k;vector<int> F;
 while(fragments>>ix>>k){F.resize(k);for(int&x:F)fragments>>x;for(int j=1;j<k;j++)for(int i=0;i<j;i++){int x=F[i],y=F[j],d=axis[addition[x][opposite[y]]];incidence[d].push_back({uint16_t(ix),uint16_t(x),uint16_t(y)});}}
 vector<Template> templates;ifstream tf(dir+"/templates.txt");int t;
 while(tf>>t){Template T{};T[0]=t;for(int a=1;a<13;a++){tf>>t;T[a]=t;}templates.push_back(T);}
 vector<array<int,3>> spaces;ifstream sf(dir+"/spaces.txt");int u,v;
 while(sf>>u>>v)spaces.push_back({41,u,v});
 if(templates.size()!=3744||spaces.size()!=11011||localAxes.size()!=13)throw runtime_error("invalid geometry inputs");
 ifstream model(dir+"/candidates.bin",ios::binary);ofstream positives(out+"/refined-candidates.bin",ios::binary);
 if(!model||!positives)throw runtime_error("invalid census paths");
 uint16_t row[3];int previous=-1;array<vector<uint16_t>,351> links;array<int,27> points{};array<int,n> local{};
 long long tested=0,retained=0;int hostCount=0;
 while(model.read(reinterpret_cast<char*>(row),sizeof(row))){
  const unsigned h=row[0],i=row[1],s=row[2];if(h>=spaces.size()||i>=templates.size()||int(h)<previous)throw runtime_error("malformed signed candidate enumeration");
  if(int(h)!=previous){
   ++hostCount;previous=h;local.fill(-1);
   for(int j=0;j<27;j++){int q=j,p=0;for(int basis:spaces[h]){for(int a=0;a<q%3;a++)p=addition[p][basis];q/=3;}points[j]=p;if(local[p]>=0)throw runtime_error("dependent space");local[p]=j;}
   for(auto& list:links)list.clear();
   unordered_map<uint32_t,int> first;
   for(int a=0;a<13;a++){
    int d=axis[points[localAxes[a]]];
    for(Incident e:incidence[d])for(int shift:points){int z=addition[e.x][shift];if(z==e.x||z==e.y)continue;
      int sum=local[addition[addition[e.x][e.y]][z]];if(sum<0)throw runtime_error("invalid ternary coset");
      int cell=27*a+sum;uint32_t label=labels[n*e.f+z];auto pair=first.emplace(label,cell);
      if(!pair.second&&pair.first->second!=cell){int other=pair.first->second;links[cell].push_back(other);links[other].push_back(cell);}
    }
   }
   for(auto& list:links){sort(list.begin(),list.end());list.erase(unique(list.begin(),list.end()),list.end());}
  }
  ++tested;const Template& T=templates[i];if(points[T[0]]!=int(s))throw runtime_error("inconsistent D41 value");bool ok=true;
  for(int a=0;a<13&&ok;a++)for(unsigned other:links[27*a+T[a]])if(T[other/27]!=other%27){ok=false;break;}
  if(ok){positives.write(reinterpret_cast<char*>(row),sizeof(row));++retained;}
 }
 if(!model.eof()||model.gcount())throw runtime_error("truncated candidate stream");
 cout<<"spaces "<<hostCount<<" input "<<tested<<" incidence-compatible "<<retained<<" excluded "<<(tested-retained)<<"\n";
 munmap(const_cast<uint32_t*>(labels),bytes);close(fd);
}
