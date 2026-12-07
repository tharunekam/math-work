// Saturate the marked incidences for one fixed pair of compulsory signed tables.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include <unistd.h>
#include <sys/wait.h>
using namespace std;
constexpr int N=2187,F=3481,COUNT=N*F;
int blocksum[81][81],negv[N];
int add(int a,int b){return blocksum[a%81][b%81]+81*blocksum[a/81][b/81];}
template<class T> vector<T> load(const string& name,int count){
 vector<T> v(count);ifstream f(name,ios::binary);
 if(!f.read(reinterpret_cast<char*>(v.data()),count*sizeof(T))||f.peek()!=EOF)throw runtime_error(name);
 return v;
}
using Line=array<uint16_t,6>;
using Row=array<pair<int,int>,13>;
struct Vertex{int global,parent,size,pos,neg,head;};
struct Edge{int a,b,head_a,head_b,anchor,known;Line line;};
struct Forest{
 const vector<uint8_t>& base;vector<int>& at;
 vector<Vertex> v;vector<Edge> e;
 int pos=-1,neg=-1,capacity_plane=-1;vector<pair<int,int>> cap,extra;
 Forest(const vector<uint8_t>& truth,vector<int>& where):base(truth),at(where){}
 ~Forest(){for(const auto &x:v)at[x.global]=-1;}
 int vertex(int k){
  if(at[k]>=0)return at[k];
  int t=v.size();at[k]=t;v.push_back({k,t,1,base[k]==1?t:-1,base[k]==2?t:-1,-1});return t;
 }
 int root(int a){int b=a;while(b!=v[b].parent)b=v[b].parent;while(a!=b){int k=v[a].parent;v[a].parent=b;a=k;}return b;}
 int value(int k){int x=at[k];if(x<0)return base[k];const auto &vroot=v[root(x)];return (vroot.pos>=0?1:0)|(vroot.neg>=0?2:0);}
 bool inside(int k){if(base[k]==1)return true;int a=at[k];return a>=0&&v[root(a)].pos>=0;}
 void join(int a,int b,int anchor,const Line& line){
  int u=vertex(a),w=vertex(b),p=root(u),q=root(w);if(p==q)return;
  int x=vertex(anchor),known=v[root(x)].pos;if(known<0)throw runtime_error("unauthenticated anchor");
  int n=e.size();e.push_back({u,w,v[u].head,v[w].head,x,known,line});v[u].head=v[w].head=n;
  if(v[p].size<v[q].size)swap(p,q);
  v[q].parent=p;v[p].size+=v[q].size;if(v[p].pos<0)v[p].pos=v[q].pos;if(v[p].neg<0)v[p].neg=v[q].neg;
  if(v[p].pos>=0&&v[p].neg>=0){pos=v[p].pos;neg=v[p].neg;}
 }
 vector<int> proof(){
  vector<int> parent(v.size(),-1),dep(v.size()),via(v.size(),-1),todo;
  for(int i=0;i<(int)v.size();++i){
   if(parent[i]>=0)continue;parent[i]=i;todo.push_back(i);
   while(!todo.empty()){
    int z=todo.back();todo.pop_back();
    for(int j=v[z].head;j>=0;){
     const auto &k=e[j];bool left=z==k.a;int w=left?k.b:k.a;int edge=j;j=left?k.head_a:k.head_b;
     if(parent[w]>=0)continue;parent[w]=z;dep[w]=dep[z]+1;via[w]=edge;todo.push_back(w);
    }
   }
  }
  vector<bool> used(e.size());vector<int> pending;
  auto path=[&](int x,int y,int bound){
   while(x!=y){
    if(dep[x]<dep[y])swap(x,y);
    int k=via[x];if(k<0||k>=bound)throw runtime_error("nonchronological witness");
    if(!used[k]){used[k]=true;pending.push_back(k);}x=parent[x];
   }
  };
  if(pos>=0)path(pos,neg,e.size());
  else if(!cap.empty())for(auto [point,x]:cap)path(x,v[root(x)].pos,e.size());
  else for(auto [x,polarity]:extra){const auto &r=v[root(x)];int source=polarity==1?r.pos:r.neg;if(source<0)throw runtime_error("translated endpoint unavailable");path(x,source,e.size());}
  while(!pending.empty()){int k=pending.back();pending.pop_back();path(e[k].anchor,e[k].known,k);}
  vector<int> answer;for(int i=0;i<(int)used.size();i++)if(used[i])answer.push_back(i);return answer;
 }
};
int main(int argc,char**argv){
 if(argc!=5)throw runtime_error("usage: native-pair-translates pairs output-prefix translator.py canonical-matcher.py");
 for(int a=0;a<81;a++)for(int b=0;b<81;b++)for(int p=1;p<81;p*=3)blocksum[a][b]+=(a/p+b/p)%3*p;
 for(int a=0;a<N;a++)negv[a]=add(a,a);
 const auto ids=load<uint32_t>("export.groups",COUNT);const auto flags=load<uint8_t>("physical-6118.bin",COUNT);
 vector<uint8_t> base(COUNT);for(int k=0;k<COUNT;k++)base[ids[k]]|=flags[k];
 if(find(base.begin(),base.end(),3)!=base.end())throw runtime_error("inconsistent starting incidence");
 vector<int> at(COUNT,-1);map<int,int> original;int a,t;
 ifstream signfile("native-initial.txt");while(signfile>>a>>t)original[a]=t;if(original.size()!=109)throw runtime_error("signed original size");
 auto bank=load<uint8_t>("native.bin",3299120);map<pair<int,int>,Row> catalogue;
 for(int i=0;i<(int)bank.size();i+=55){
  int mark=bank[i];if(mark!=19&&mark!=33)continue;int row=bank[i+1]+256*bank[i+2];Row ds{};
  for(int n=0;n<13;n++){int j=i+3+4*n;ds[n]={bank[j]+256*bank[j+1],bank[j+2]+256*bank[j+3]};}
  catalogue[{mark,row}]=ds;
 }
 ifstream request(argv[1]);int left,right;
 while(request>>left>>right){
  string dest=string(argv[2])+"-"+to_string(left)+"-"+to_string(right)+".txt";
  if(ifstream(dest).good())continue;
  map<int,int> table=original;
  for(auto k:{make_pair(19,left),make_pair(33,right)})for(auto [d,s]:catalogue.at(k)){
   const auto it=table.find(d);if(it!=table.end()&&it->second!=s)throw runtime_error("incompatible table");table[d]=s;
  }
  vector<pair<int,int>> signs(table.begin(),table.end());
  Forest f(base,at);vector<uint8_t> done(COUNT);int waves=0,nanchors=0;uint64_t tests=0;
  while(true){
   int added=0;waves++;
   for(int i=0;i<COUNT&&f.pos<0&&f.capacity_plane<0;i++){
    if(done[i]||!f.inside(ids[i]))continue;
    done[i]=1;added++;int m=i/N,x=i%N;
    for(auto [d,s]:signs){
     if(f.pos>=0)break;
     for(int u:{d,negv[d]}){
      int y=add(x,u),z=add(s,negv[add(x,y)]);if(y>=z)continue;
      if(x==y||x==z)throw runtime_error("non-Steiner signed table");tests++;
      int k=ids[m*N+y],l=ids[m*N+z];if(k!=l)f.join(k,l,ids[i],Line{(uint16_t)m,(uint16_t)x,(uint16_t)y,(uint16_t)z,(uint16_t)d,(uint16_t)s});
      if(f.pos>=0)break;
     }
    }
   }
   nanchors+=added;
   if(f.pos<0){
    for(int m=0;m<F&&f.capacity_plane<0;m++){
     int n=0;for(int x=0;x<N;x++)if(f.inside(ids[m*N+x])&&++n==28){f.capacity_plane=m;break;}
    }
    if(f.capacity_plane>=0)for(int x=0;x<N&&f.cap.size()<28;x++)if(f.inside(ids[f.capacity_plane*N+x]))f.cap.push_back({x,f.vertex(ids[f.capacity_plane*N+x])});
   }
   if(f.pos>=0||f.capacity_plane>=0||!added)break;
  }
  if(f.pos<0&&f.capacity_plane<0){
   string tag=dest.substr(0,dest.size()-4);
   vector<uint8_t> state(COUNT);for(int i=0;i<COUNT;i++)state[i]=f.value(ids[i]);
   {ofstream bin(tag+".ledger",ios::binary);bin.write(reinterpret_cast<char*>(state.data()),state.size());if(!bin)throw runtime_error("conditional ledger");}
   string l=to_string(left),r=to_string(right);pid_t child=fork();if(child<0)throw runtime_error("fork");
   if(!child){execlp("python3","python3",argv[3],argv[4],tag.c_str(),l.c_str(),r.c_str(),(char*)nullptr);_exit(127);}
   int code=0;if(waitpid(child,&code,0)!=child||!WIFEXITED(code)||WEXITSTATUS(code)!=0)throw runtime_error("plane matcher failed");
   ifstream claims(tag+".claims");int cell,val;while(claims>>cell>>val){
    if(cell<0||cell>=COUNT||!(val==1||val==2)||state[cell]!=val)throw runtime_error("invalid translated endpoint");
    f.extra.push_back({f.vertex(ids[cell]),val});
   }
   remove((tag+".ledger").c_str());remove((tag+".claims").c_str());
  }
  ofstream out(dest+".partial");
  string status=f.pos>=0?"opposite":f.capacity_plane>=0?"capacity":!f.extra.empty()?"translated-conflict":"translated-open";
  out<<status<<" "<<left<<" "<<right<<" "<<waves<<" "<<nanchors<<" "<<tests<<" "<<f.e.size()<<"\n";
  if(status!="translated-open"){
   vector<int> proof=f.proof();out<<proof.size()<<"\n";
   for(int e:proof){for(int k:f.e[e].line)out<<k<<" ";out<<"\n";}
   if(status=="opposite")out<<f.v[f.pos].global<<" "<<f.v[f.neg].global<<"\n";
   else if(f.capacity_plane>=0){out<<f.capacity_plane;for(auto [x,k]:f.cap)out<<" "<<x;out<<"\n";}
  }
  out.close();if(!out||rename((dest+".partial").c_str(),dest.c_str()))throw runtime_error("checkpoint");
  cout<<status<<" "<<left<<" "<<right<<" "<<waves<<" "<<nanchors<<" "<<tests<<" "<<f.e.size()<<endl;
 }
}
