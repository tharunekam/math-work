// Backward-slice a textual CaDiCaL LRAT tape to the actual final empty clause.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
struct Row {int from=-1,length=0;};
int main(int argc,char** argv) {
  if(argc!=3)return 2;
  std::ifstream input(argv[1]); if(!input)return 3;
  std::vector<Row> rows;std::vector<int> pool,v;std::string line;int empty=-1;
  auto parse=[&]()->bool{
    const char* s=line.data();const char* end=s+line.size();v.clear();
    while(s<end){while(s<end&&(*s==' '||*s=='\t'||*s=='\r'))++s;if(s==end)break;
      if(*s=='d')return false;int n;auto r=std::from_chars(s,end,n);if(r.ec!=std::errc{})throw std::runtime_error("invalid integer");v.push_back(n);s=r.ptr;
    }
    return !v.empty();
  };
  while(std::getline(input,line)){if(!parse())continue;
    auto k=std::find(v.begin()+1,v.end(),0);if(k==v.end()||v.back()!=0)throw std::runtime_error("invalid tail");
    if(v[0]>=static_cast<int>(rows.size()))rows.resize(v[0]+1);
    rows[v[0]]={static_cast<int>(pool.size()),static_cast<int>(v.end()-k-2)};
    for(auto it=k+1;it!=v.end()-1;it++){if(*it<=0||*it>=v[0])throw std::runtime_error("not positive-RUP");pool.push_back(*it);}
    if(k==v.begin()+1)empty=v.front();
  }
  if(empty<0)return 4;std::vector<uint8_t> needed(rows.size());needed[empty]=1;
  for(int i=empty;i>=0;--i){if(!needed[i]||rows[i].from<0)continue;for(int j=0;j<rows[i].length;++j)needed[pool[rows[i].from+j]]=1;}
  input.clear();input.seekg(0);std::ofstream out(argv[2]);if(!out)return 5;
  while(std::getline(input,line)){if(!parse())continue;if(needed[v[0]])out<<line<<"\n";}
  if(!out)return 6;return 0;
}
