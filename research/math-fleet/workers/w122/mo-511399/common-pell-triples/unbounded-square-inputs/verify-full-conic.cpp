#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
// Coefficients are stored in ascending powers of r over F17.
// An empty vector denotes the zero polynomial.
using namespace std;
using Poly=vector<int>;constexpr int p=17;int invs[17];int m;
int md(int a){a%=p;return a<0?a+p:a;}
void trim(Poly &v){while(!v.empty()&&!v.back())v.pop_back();}
int deg(const Poly&a){return (int)a.size()-1;}
Poly add(Poly a,const Poly&b,int t=1,int shift=0){if(a.size()<b.size()+shift)a.resize(b.size()+shift);for(int i=0;i<(int)b.size();i++)a[i+shift]=md(a[i+shift]+t*b[i]);trim(a);return a;}
Poly scl(Poly a,int n){for(int &i:a)i=md(i*n);trim(a);return a;}
Poly mul(const Poly&a,const Poly&b){if(a.empty()||b.empty())return{};Poly o(a.size()+b.size()-1);for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)b.size();j++)o[i+j]+=a[i]*b[j];for(int &i:o)i=md(i);trim(o);return o;}
pair<Poly,Poly> divi(Poly a,const Poly&b){if(b.empty())throw runtime_error("div0");Poly q(max(0,deg(a)-deg(b)+1));while(deg(a)>=deg(b)){int j=deg(a)-deg(b),k=q[j]=a.back()*invs[b.back()]%17;for(int i=0;i<(int)b.size();i++)a[i+j]=md(a[i+j]-k*b[i]);trim(a);}return {q,a};}
Poly power(Poly a,int n){Poly b={1};while(n){if(n%2)b=mul(b,a);n/=2;if(n)a=mul(a,a);}return b;}
Poly mono(Poly a){return scl(a,invs[a.back()]);}
bool squareMonic(const Poly&v){if(v.empty()||deg(v)%2)return false;Poly w=mono(v),o(deg(w)/2+1);o.back()=1;int d=deg(o);for(int j=d-1;j>=0;j--){int val=w[d+j];for(int l=j+1;l<=d;l++)val-=o[l]*o[d+j-l];o[j]=md(val*9);}return mul(o,o)==w;}
int eval(const Poly&a,int r){int v=0;for(int i=deg(a);i>=0;i--)v=(r*v+a[i])%17;return v;}
struct pairq{int a,b;};pairq plusq(pairq a,pairq b){return {md(a.a+b.a),md(a.b+b.b)};}
pairq timesq(pairq a,pairq b){return {md(a.a*b.a+m*a.b*b.b),md(a.a*b.b+a.b*b.a)};}
pairq invq(pairq a){int v=invs[md(a.a*a.a-m*a.b*a.b)];return {md(v*a.a),md(-v*a.b)};}
// Recover F/U from its root approximation modulo M^(2n).
pair<Poly,Poly> euclid(const Poly& local,const Poly& modulus,const Poly& M,const Poly& D,int n){
    Poly f0=modulus,f1=local,u0={},u1={1};
    while(deg(f1)>2*n){auto div=divi(f0,f1);Poly u2=add(u0,mul(div.first,u1),-1);f0=f1;f1=div.second;u0=u1;u1=u2;}
    if(f1.empty()||deg(u1)>2*n-deg(D)/2||divi(f1,M).second.empty())return {{},{}};

    return {f1,u1};
}
// Independently impose the degree bound on U*S modulo M^(2n).
pair<Poly,Poly> linearSystem(const Poly& local,const Poly& modulus,const Poly& M,const Poly& D,int n){
    int cols=2*n-deg(D)/2+1,rows=2*n-1;
    if(cols<=0)return {{},{}};
    vector<vector<unsigned char>> A(rows,vector<unsigned char>(cols));
    Poly col=local;
    for(int j=0;j<cols;j++){
     for(int i=0;i<rows;i++)if(2*n+1+i<=deg(col))A[i][j]=col[2*n+1+i];
     col.insert(col.begin(),0);if(deg(col)==4*n)col=add(col,modulus,-col.back());
    }
    vector<int> piv;int rank=0;
    for(int j=0;j<cols&&rank<rows;j++){
     int i=rank;while(i<rows&&!A[i][j])i++;if(i==rows)continue;
     swap(A[rank],A[i]);int v=invs[A[rank][j]];
     for(int w=j;w<cols;w++)A[rank][w]=A[rank][w]*v%17;
     for(i=rank+1;i<rows;i++)if(A[i][j]){
      int a=A[i][j];for(int w=j;w<cols;w++)A[i][w]=(289+A[i][w]-a*A[rank][w])%17;
     }
     piv.push_back(j);rank++;
    }
    if(rank==cols)return {{},{}};
    if(cols-rank!=1)throw runtime_error("ambiguous linear kernel");
    Poly u1(cols);for(int z=0;z<cols;z++)if(find(piv.begin(),piv.end(),z)==piv.end())u1[z]=1;
    for(int i=rank-1;i>=0;i--){int v=0;for(int j=piv[i]+1;j<cols;j++)v-=A[i][j]*u1[j];u1[piv[i]]=md(v);}
    trim(u1);
    Poly f1=divi(mul(u1,local),modulus).second;
    if(f1.empty()||deg(f1)>2*n||divi(f1,M).second.empty())throw runtime_error("bad rational reconstruction");

    return {f1,u1};
}
void pass(int k,int zz,int ww,vector<Poly> fs){
 m=md(k*invs[md(k-4)]);Poly M={md(-m),0,1},r={0,1};
 vector<Poly> powers(110);powers[0]={1};for(int i=1;i<110;i++)powers[i]=mul(powers[i-1],M);
 Poly delta={md(2*m*zz),md(-2*ww)},vnum=add(scl(M,zz),delta),hnum=scl(add(mul(vnum,vnum),powers[2],-1),9);
 Poly c=add(add(scl(mul(hnum,hnum),k*k),scl(mul(hnum,powers[2]),k*k+2*k)),scl(powers[4],2*k+1));
 Poly wnum=add(scl(M,ww),mul(r,delta));
 if(mul(fs[0],fs[1])!=mono(add(hnum,powers[2])) || mul(fs[2],fs[3])!=mono(add(hnum,scl(powers[2],md(2*invs[k])))))throw runtime_error("split c=1 fibers");
 for(int i=0;i<4;i++)if(!divi(add(wnum,scl(vnum,(i%2?-1:1)*(i<2?1:m))),fs[i]).second.empty())throw runtime_error("rational c=1 pair");
 const int hs5[4]={7,7,12,12},hs16[4]={5,5,13,13};const int *hs=k==5?hs5:hs16;
 Poly c2={1},combined={1};for(const auto& f:fs)combined=mul(combined,f);
 Poly der(combined.size()-1);for(int i=1;i<(int)combined.size();i++)der[i-1]=md(i*combined[i]);trim(der);
 for(Poly g=combined;!der.empty();){auto h=divi(g,der).second;g=der;der=h;if(der.empty()&&deg(g)!=0)throw runtime_error("ramified reduction");}
 for(int i=0;i<4;i++){const auto& f=fs[4+i];c2=mul(c2,f);if(!divi(add(hnum,powers[2],-hs[i]),f).second.empty())throw runtime_error("bad c=2 fiber");for(int b=0;b<17;b++)if(eval(f,b)==0)throw runtime_error("reducible c=2 factor");}
 if(c2!=mono(add(c,powers[4],-2)) || divi(combined,M).second.empty())throw runtime_error("wrong coefficient factors");
 map<int,int> survives;vector<vector<int>> accepted;vector<Poly> numerators;int tested=0,Ds=0;
 vector<int> sqroot(17,-1);for(int i=0;i<17;i++)sqroot[i*i%17]=i;
 auto checkWord=[&](int n,const Poly& f,int key){
  Poly x=scl(add(f,powers[n],-3),13); // 1/4=13 mod 17
  Poly a=add(powers[n],x),b=add(powers[n],x,2),cc=add(powers[n+4],mul(c,x));tested++;
  int charsign=0;
  for(int z=0;z<17;z++){int val=eval(a,z)*eval(b,z)*eval(cc,z)%17;if(!val)continue;int w=sqroot[val]<0?-1:1;if(charsign&&charsign!=w)return;charsign=w;}
  if(squareMonic(mul(mul(a,b),cc))){accepted.push_back({n,key});numerators.push_back(x);survives[n]++;cout<<"OK "<<k<<" "<<n<<" "<<key<<" [";for(int i:x)cout<<i<<",";cout<<"]\n";}
 };
 // The constant nonsquare gives the traces of all norm-one torus units.
 Poly rminusdA={0,1},rminusdB={16};Poly AA={1},BB;
 for(int n=1;n<=52;n++){
  for(int u=0;u<2;u++){Poly cA=add(mul(AA,rminusdA),scl(BB,-m)),cB=add(mul(BB,rminusdA),AA,-1);AA=cA;BB=cB;}
  for(int a=0;a<17;a++)for(int b=0;b<17;b++)if(md(a*a-m*b*b)==1)checkWord(n,add(scl(AA,a),scl(BB,m*b)),0);
 }
 for(int mask=1;mask<(1<<fs.size());mask++){
  // The final four quadratics lie in two pairs above the conjugate h-roots.
  int cc=mask>>4;if(__builtin_popcount(cc&3)!=__builtin_popcount((cc>>2)&3))continue;
  Poly base={1};for(int i=0;i<(int)fs.size();i++)if(mask>>i&1)base=mul(base,fs[i]);
  for(int unit:{1,3}){ // 3 is nonsquare in F17
   Poly D=scl(base,unit);vector<pairq> ds,ss(105);Poly t=D;
   while(!t.empty()){auto [q,rem]=divi(t,M);rem.resize(2);ds.push_back({rem[0],rem[1]});t=q;}
   bool found=false;for(int i=0;i<17&&!found;i++)for(int j=0;j<17&&!found;j++){auto w=timesq({i,j},{i,j});if(w.a==ds[0].a&&w.b==ds[0].b){ss[0]={i,j};found=true;}}
   if(!found)continue;Ds++;
   // Write r²=m+M and lift the chosen root through 104 M-adic coefficients.
   // The term from b_i*b_j*r² contributes once at the next M-power.
   pairq ii=invq({md(2*ss[0].a),md(2*ss[0].b)});
   Poly local={ss[0].a,ss[0].b};trim(local);
   for(int e=1;e<104;e++){
    pairq c0=e<(int)ds.size()?ds[e]:pairq{0,0};
    for(int i=1;i<e;i++){auto v=timesq(ss[i],ss[e-i]);c0=plusq(c0,{-v.a,-v.b});}
    for(int i=0;i<e;i++)c0.a=md(c0.a-ss[i].b*ss[e-1-i].b);
    ss[e]=timesq(c0,ii);
    Poly coeff={ss[e].a,ss[e].b};trim(coeff);local=add(local,mul(coeff,powers[e]));
    if(e%2==0)continue;
    int n=(e+1)/2;
    auto E=euclid(local,powers[2*n],M,D,n),L=linearSystem(local,powers[2*n],M,D,n);
    if(E.first.empty()!=L.first.empty())throw runtime_error("reconstruction disagreement");
    if(E.first.empty())continue;
    if(mul(E.first,L.second)!=mul(E.second,L.first))throw runtime_error("different rational approximant");
    auto [f1,u1]=E;
    Poly norm=add(mul(f1,f1),mul(D,mul(u1,u1)),-1);
    if(deg(norm)!=4*n||norm!=scl(powers[2*n],norm.back()))throw runtime_error("bad reconstructed norm");
    int v=sqroot[norm.back()];if(v<0)continue;
    checkWord(n,scl(f1,invs[v]),mask*4+unit);checkWord(n,scl(f1,-invs[v]),mask*4+unit);
   }
  }
 }
 const vector<vector<int>> expected={{4,0},{2,13},{2,15},{2,49},{2,51},{4,63},{4,k==5?1021:1023}};
 const vector<Poly> expected5={{13,4,6,9,9,12,5,12,1},{5,4,3,11,7},{15,11,12,9,4},{3,13,4,6,11},{1,6,2,8,15},{15,2,3,13,13,6,11,6,9},{9,4,16,9,6,12,2,12,2}};
 const vector<Poly> expected16={{12,12,1,12,11,9,8,4,3},{0,5,12,8},{9,8,4,6,4},{13,12,11,9,2},{6,9,16,11,14},{6,6,9,6,14,13,4,2,10},{16,12,6,12,16,9,14,4,4}};
 if(numerators!=(k==5?expected5:expected16))throw runtime_error("unexpected target numerator");
 if(Ds!=94||tested!=2924||accepted!=expected)throw runtime_error("incomplete finite certificate");
 cout<<"END "<<k<<" divisors "<<Ds<<" tested "<<tested<<" survivors";for(auto [n,h]:survives)cout<<" "<<n<<":"<<h;cout<<endl;
}
int main(){for(int i=1;i<17;i++)for(int j=1;j<17;j++)if(i*j%17==1)invs[i]=j;
 pass(5,3,7,{{5,13,1},{5,16,1},{5,12,1},{5,14,1},{15,2,1},{13,12,1},{14,7,1},{3,11,1}});
 pass(16,14,1,{{7,11,1},{7,14,1},{7,1,1},{7,2,1},{16,1,1},{2,10,1},{1,7,1},{15,15,1}});
}
