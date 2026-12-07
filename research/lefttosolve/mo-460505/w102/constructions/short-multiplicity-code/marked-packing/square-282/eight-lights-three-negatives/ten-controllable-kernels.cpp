#include "canonical-ten-geometry.hpp"
#include <bitset>
#include <string>
using Triple=array<int,3>;
int startChart=0,endChart=9999;
using Distribution=map<int,vector<int>>;
struct Case {int id,sign;Shape core;uint64_t considered=0,real=0;};
// Truth of rank and discriminant for a symmetric form on at most three basis rows.
pair<int,int> invariants(array<array<int,3>,3> gram,int n){
 int det=1,rank=0;
 for(int i=0;i<n;i++){
  int d=i;while(d<n&&!gram[d][d])++d;
  if(d==n){int a=-1,b=-1;for(int j=i;j<n&&a<0;j++)for(int k=j+1;k<n;k++)if(gram[j][k]){a=j;b=k;break;}
   if(a<0)break;
   for(int j=0;j<n;j++)gram[a][j]=(gram[a][j]+gram[b][j])%3;
   for(int j=0;j<n;j++)gram[j][a]=(gram[j][a]+gram[j][b])%3;d=a;
  }
  swap(gram[i],gram[d]);for(int j=0;j<n;j++)swap(gram[j][i],gram[j][d]);
  int v=gram[i][i];det=det*v%3;rank++;
  for(int j=i+1;j<n;j++)for(int k=i+1;k<n;k++)gram[j][k]=(gram[j][k]+2*v*gram[j][i]*gram[i][k])%3;
 }
 return {rank,det};
}
class FlatCensus{
 int rank,disc,kernelDimension;
 vector<Case> cases;
 ofstream& summary;ofstream& positives;
 using Mask=bitset<96>;
 array<Mask,N> permitted;
 array<array<int,243>,243> dotlow,dothigh;
 uint64_t count=0;int chart=0;
 int dot(int a,int b)const{return (dotlow[a%243][b%243]+dothigh[a/243][b/243])%3;}
 bool keep(const vector<int>& vectors,int m,int radical)const{
  array<array<int,3>,3> gram{};
  for(int i=0;i<m;i++)for(int j=0;j<=i;j++)gram[i][j]=gram[j][i]=dot(vectors[i],vectors[j]);
  auto [r,s]=invariants(gram,m);return r==m-radical && s==((radical%2)?3-disc:disc);
 }
 void test(int a,int b,int c,const Mask& possible){
  int b1=rep(quotient(a,b)),c1=c?rep(quotient(b1,rep(quotient(a,c)))):0;
  for(int j=0;j<(int)cases.size();j++)if(possible[j]){
   auto& cas=cases[j];++cas.considered;Shape S=cas.core;
   for(auto& x:S.coords){x=rep(quotient(b1,rep(quotient(a,x))));if(c1)x=rep(quotient(c1,x));}
   array<int,3> neg;if(!recover(S.coords,10-kernelDimension,neg))throw runtime_error("failed physical tensor after abstract classification");
   bool good=true;
   for(int u:neg){auto it=find(S.coords.begin(),S.coords.end(),u);if(it==S.coords.end())S.coords.push_back(u);else if(it-S.coords.begin()<12)good=false;}
   if(!good)continue;array<bool,N> forbidden{};if(!protected_points(S,forbidden))continue;
   ++cas.real;uint16_t packet[8]={(uint16_t)cas.id,(uint16_t)cas.sign,(uint16_t)a,(uint16_t)b,(uint16_t)c,(uint16_t)neg[0],(uint16_t)neg[1],(uint16_t)neg[2]};
   // File format is eight unsigned 16-bit integers, little endian.
   for(uint16_t val:packet){positives.put(char(val&255));positives.put(char(val>>8));}

  }
 }
 void consume(int u,int v,int w){
  ++count;auto uv=secant(u,v);Mask active=permitted[u]&permitted[v]&permitted[uv[0]]&permitted[uv[1]];if(!w){if(active.any())test(u,v,w,active);return;}active&=permitted[w];
  if(active.none())return;for(int t:{u,v,uv[0],uv[1]}){auto p=secant(t,w);active&=permitted[p[0]];active&=permitted[p[1]];if(active.none())return;}
  test(u,v,w,active);
 }
 // RREF basis vectors of a row space with these pivot positions.
 void rowoptions(const vector<int>& pv,int n,vector<vector<int>>& opts){
  opts.clear();
  for(int a:pv){
   vector<int> v{pow3[a]};
   for(int k=a+1;k<n;k++)if(find(pv.begin(),pv.end(),k)==pv.end()){size_t now=v.size();for(size_t i=0;i<now;i++){v.push_back(v[i]+pow3[k]);v.push_back(v[i]+2*pow3[k]);}}
   opts.push_back(move(v));
  }
 }
 template<class F>void pivots(int n,int k,int first,vector<int>& picked,F& run){
  if(k==0){run(picked);return;}
  for(int j=first;j<=n-k;j++){picked.push_back(j);pivots(n,k-1,j+1,picked,run);picked.pop_back();}
 }
 void extend(const vector<int>& basis,const vector<int>& pv){
  int m=basis.size(),additional=kernelDimension-m;
  if(additional==0){consume(rep(basis[0]),rep(basis[1]),m==3?rep(basis[2]):0);return;}
  vector<int> reps{0};
  // Vectors of E/U have a unique representative vanishing at U's pivot columns.
  for(int k=0;k<rank;k++)if(find(pv.begin(),pv.end(),k)==pv.end()){size_t now=reps.size();for(size_t i=0;i<now;i++){reps.push_back(reps[i]+pow3[k]);reps.push_back(reps[i]+2*pow3[k]);}}
  vector<int> sel;auto process=[&](const vector<int>& radp){
   vector<vector<int>> o;rowoptions(radp,10-rank,o);
   for(int x:o[0])for(int z:reps){
    int r=rep(pow3[rank]*x+z);
    if(additional==1){if(m==2)consume(rep(basis[0]),rep(basis[1]),r);else consume(rep(basis[0]),r,0);}
    else for(int y:o[1])for(int t:reps)consume(rep(basis[0]),r,rep(pow3[rank]*y+t));
   }
  };pivots(10-rank,additional,0,sel,process);
 }
 void searchPart(int m,int radical){
  vector<int> picked;int targetRank=m-radical;
  auto process=[&](const vector<int>& pv){
   int ordinal=chart++;if(ordinal<startChart||ordinal>=endChart)return;
   vector<vector<int>> opts;rowoptions(pv,rank,opts);
   if(!targetRank){for(auto& opt:opts)opt.erase(remove_if(opt.begin(),opt.end(),[&](int v){return dot(v,v)!=0;}),opt.end());}
   if(m==1){for(int a:opts[0]){vector<int> v{a};if(keep(v,m,radical))extend(v,pv);}return;}
   for(int a:opts[0])for(int b:opts[1]){
    int aa=dot(a,a),bb=dot(b,b),ab=dot(a,b);
    if(!targetRank&&(aa||bb||ab))continue;
    if(targetRank<=1&&(aa*bb+2*ab*ab)%3)continue;
    if(m==2){vector<int> v{a,b};if(keep(v,m,radical))extend(v,pv);continue;}
    for(int c:opts[2]){
     int cc=dot(c,c),ac=dot(a,c),bc=dot(b,c);
     if(!targetRank){if(ac||bc||cc)continue;consume(rep(a),rep(b),rep(c));continue;}
     if(targetRank==1){
      int expected=radical%2?3-disc:disc;
      if((aa&&aa!=expected)||(bb&&bb!=expected)||(cc&&cc!=expected)||!(aa||bb||cc))continue;
      if((aa*cc+2*ac*ac)%3||(bb*cc+2*bc*bc)%3||(aa*bc+2*ab*ac)%3||(bb*ac+2*ab*bc)%3||(cc*ab+2*ac*bc)%3)continue;
      consume(rep(a),rep(b),rep(c));continue;
     }
     vector<int> v{a,b,c};if(keep(v,m,radical))extend(v,pv);
    }
   }
  };pivots(rank,m,0,picked,process);
 }
 public:
 FlatCensus(int s,int d,int kd,vector<Case> source,ofstream& o,ofstream& pos):rank(s),disc(d),kernelDimension(kd),cases(move(source)),summary(o),positives(pos){
  if(cases.size()>96)throw runtime_error("too many signed patterns");
  for(int i=0;i<243;i++)for(int j=0;j<243;j++){
   int low=0,high=0;
   for(int k=0;k<5;k++){int v=digit(i,k)*digit(j,k);if(k<rank)low+=v*((k==rank-1)?disc:1);if(k+5<rank)high+=v*((k+5==rank-1)?disc:1);}
   dotlow[i][j]=low%3;dothigh[i][j]=high%3;
  }
  for(int i=0;i<(int)cases.size();i++){array<bool,N> forbid{};if(!protected_points(cases[i].core,forbid))throw runtime_error("singular original cap");for(int x=1;x<N;x++)if(rep(x)==x&&!forbid[x])permitted[x].set(i);}
 }
 void run(){for(int m=1;m<=kernelDimension;m++){int rad=rank-3-m;if(rad<0||rad>m||kernelDimension-m>10-rank)continue;if(rad==m&&(rad%2?3-disc:disc)!=1)continue;searchPart(m,rad);}
  for(auto& c:cases)summary<<c.id<<' '<<c.sign<<' '<<rank<<' '<<disc<<' '<<count<<' '<<c.considered<<' '<<c.real<<'\n';summary.flush();
  cerr<<"rank "<<rank<<" determinant "<<disc<<": "<<count<<" admissible standard kernels in selected charts, "<<chart<<" total charts, "<<cases.size()<<" signed inputs"<<endl;
 }
};
int main(int argc,char** argv){
 if(argc!=8)return 1;startChart=atoi(argv[6]);endChart=atoi(argv[7]);prepare();prepare_factors();ifstream in(argv[1]);ofstream stats(argv[2]),positive(argv[3]);map<pair<int,int>,vector<Case>> groups;
 int id,sg,n,s,d;while(in>>id>>sg>>n>>s>>d){Case c{};c.id=id;c.sign=sg;c.core.coords.resize(n);for(auto& b:c.core.blocks)for(int& x:b)in>>x;for(int& x:c.core.coords){in>>x;x=rep(x);}
 if(s-3<=2*atoi(argv[5])&&(atoi(argv[4])==0||atoi(argv[4])==s))groups[{s,d}].push_back(move(c));}
 for(auto& [key,cases]:groups){FlatCensus scan(key.first,key.second,atoi(argv[5]),move(cases),stats,positive);scan.run();}
}
