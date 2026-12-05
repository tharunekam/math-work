// Strict replay of a deletion-free, positive-hint LRAT file. Each deduction ends at its conflicting clause.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdlib>
struct Row{int begin=-1,size=0;};
void need(bool valid,const char* what){if(!valid)throw std::runtime_error(what);}
void readints(const std::string& line,std::vector<int>& v){
 v.clear();const char* p=line.data();const char* e=p+line.size();
 while(p<e){while(p<e&&(*p==' '||*p=='\t'||*p=='\r'))++p;if(p==e)break;int n;auto r=std::from_chars(p,e,n);need(r.ec==std::errc()&&r.ptr>p,"integer");v.push_back(n);p=r.ptr;}
}
int main(int argc,char** argv){
 need(argc==3,"CNF and trimmed LRAT required");std::ifstream cf(argv[1]),proof(argv[2]);need(bool(cf)&&bool(proof),"input");
 std::string p,cnf,line;int n,base;cf>>p>>cnf>>n>>base;need(p=="p"&&cnf=="cnf","header");std::getline(cf,line);
 std::vector<int> pool,v,touched;std::vector<Row> db(base+1);std::vector<int8_t> a(n+1);std::vector<bool> original(base+1);
 auto store=[&](int id,const int* start,const int* end){if(int(db.size())<=id)db.resize(id+1);need(db[id].begin<0,"duplicate ID");db[id]={int(pool.size()),int(end-start)};pool.insert(pool.end(),start,end);};
 for(int k=1;k<=base;k++){need(bool(std::getline(cf,line)),"missing base");readints(line,v);need(!v.empty()&&v.back()==0,"base terminator");for(size_t j=0;j+1<v.size();j++)need(v[j]!=0&&std::abs(v[j])<=n,"base literal");store(k,v.data(),v.data()+v.size()-1);}
 unsigned long long steps=0,hints=0;int last=base,empty=0;
 while(std::getline(proof,line)){
  readints(line,v);if(v.empty())continue;
  need(v.size()>=4&&v.front()>last&&v.back()==0&&empty==0,"ordered nonempty hint line");int id=v.front();auto je=std::find(v.begin()+1,v.end()-1,0);need(je!=v.end()-1,"clause terminator");int mark=je-v.begin();need(mark+1<int(v.size())-1,"absent hints");
  for(int j=1;j<mark;j++){int l=v[j],b=std::abs(l);need(b>0&&b<=n&&a[b]==0,"duplicate learned literal");a[b]=l>0?-1:1;touched.push_back(b);}
  for(int j=mark+1;j<int(v.size())-1;j++){int h=v[j];need(h>0&&h<int(db.size())&&db[h].begin>=0&&h<id,"unavailable hint");if(h<=base)original[h]=true;auto row=db[h];int lone=0,live=0;
   for(int k=0;k<row.size;k++){int l=pool[row.begin+k],val=a[std::abs(l)];if(!val){live++;lone=l;}else need((val>0)!=(l>0),"satisfied hint");}
   if(j+1==int(v.size())-1){need(live==0,"no final conflict");}else{need(live==1,"nonunit hint");a[std::abs(lone)]=lone>0?1:-1;touched.push_back(std::abs(lone));}hints++;
  }
  for(int b:touched)a[b]=0;touched.clear();store(id,v.data()+1,v.data()+mark);last=id;steps++;if(mark==1)empty=id;
 }
 need(empty!=0,"missing empty conclusion");
 std::cout<<"{\"variables\":"<<n<<",\"clauses\":"<<base<<",\"retained_steps\":"<<steps<<",\"retained_hints\":"<<hints<<",\"used_original\":"<<std::count(original.begin(),original.end(),true)<<",\"empty\":"<<empty<<"}\n";
}
