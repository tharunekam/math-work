// Enumerate graphs of alternating forms on subspaces of one chosen half of a Witt basis.
#include <array>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <fstream>
#include <iostream>
using namespace std;
const int pow3[]={1,3,9,27,81,243,729,2187,6561,19683,59049};
int add3[729][729],neg3[729],rep3[729];
struct Model{
 int shape,mask,negative,n,r,sign,w,dim,rad;array<array<int,4>,6> bs;
 array<int,17> base{};array<array<bool,17>,17> doubled{};vector<array<uint8_t,17>> eval;
 int rref[5][5]{},piv[5]{},t;uint64_t total=0,valid=0;ofstream&out;
 Model(ofstream& s):out(s){}
 void assess(const array<int,5>& idx){
  total++;auto X=base;
  for(int j=0;j<w;j++)for(int i=0;i<n;i++)X[i]+=pow3[rad+j]*eval[idx[j]][i];
  array<uint8_t,729> T{};for(int i=0;i<n;i++){X[i]=rep3[X[i]];if(!X[i]||T[X[i]])return;T[X[i]]=1;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   if(T[rep3[add3[X[i]][X[j]]]]||T[rep3[add3[X[i]][neg3[X[j]]]]])return;
  }
  array<int,729> owner{};auto reserve=[&](int kind,int i,int j){int a=X[i],b=X[j];for(int q:{rep3[add3[a][b]],rep3[add3[a][neg3[b]]]}){if(owner[q]&&owner[q]!=kind)return false;owner[q]=kind;}return true;};
  for(int k=0;k<6;k++)for(int a:bs[k])for(int b:bs[k])if(a<b&&!reserve(k+1,a,b))return;
  for(int h=0;h<4;h++)for(int a=4;a<n;a++)if(!doubled[h][a]&&!reserve(10+h,h,a))return;
  valid++;out<<shape<<' '<<mask<<' '<<negative<<' '<<dim;for(int i=0;i<n;i++)out<<' '<<X[i];out<<'\n';
 }
 void graph(){array<int,5> ref{};int z=0;
  for(int k=0;k<w;k++){if(find(piv,piv+t,k)!=piv+t)continue;int v=pow3[k];for(int i=0;i<t;i++)v+=((3-rref[i][k])%3)*pow3[piv[i]];ref[z++]=v;}
  int bmax=sign?pow3[t]:1;for(int q=0;q<bmax;q++){
   array<int,5>b{};int p=q;for(int i=0;i<t;i++){b[i]=p%3;p/=3;}
   for(int alt=0;alt<pow3[t*(t-1)/2];alt++){int tx=alt;int M[5][5]{};
    for(int i=0;i<t;i++)for(int j=0;j<t;j++)M[i][j]=sign*b[i]*b[j]%3;
    for(int i=0;i<t;i++)for(int j=i+1;j<t;j++){int u=tx%3;tx/=3;M[i][j]=(M[i][j]+u)%3;M[j][i]=(M[j][i]+3-u)%3;}
    for(int i=0;i<t;i++){int v=sign?b[i]*pow3[2*w]:0;for(int j=0;j<w;j++)v+=rref[i][j]*pow3[w+j];for(int j=0;j<t;j++)v+=M[i][j]*pow3[piv[j]];ref[z+i]=v;}
    assess(ref);
   }
  }
 }
 void freeentries(int i,int j){if(i==t){graph();return;}
  if(j>=w){freeentries(i+1,i+1<t?piv[i+1]+1:w);return;}
  if(find(piv,piv+t,j)!=piv+t){freeentries(i,j+1);return;}
  for(int v=0;v<3;v++){rref[i][j]=v;freeentries(i,j+1);}rref[i][j]=0;
 }
 void build(int j,int pos){if(j==t){for(int i=0;i<t;i++)rref[i][piv[i]]=1;freeentries(0,t?piv[0]+1:w);for(int i=0;i<t;i++)rref[i][piv[i]]=0;return;}
  for(int s=pos;s<=w-(t-j);s++){piv[j]=s;build(j+1,s+1);}
 }
 void go(){for(t=0;t<=w;t++)build(0,0);}
};
int main(int argc,char**argv){if(argc!=3)return 1;for(int i=0;i<729;i++)for(int j=0;j<729;j++)add3[i][j]=(i%3+j%3)%3+3*add3[i/3][j/3];
 for(int i=0;i<729;i++){neg3[i]=add3[i][i];rep3[i]=min(i,neg3[i]);}
 ifstream in(argv[1]);ofstream out(argv[2]);uint64_t total=0,passed=0;while(true){Model m(out);if(!(in>>m.shape>>m.mask>>m.negative>>m.n>>m.r>>m.sign>>m.w>>m.dim>>m.rad))break;
  for(auto&b:m.bs){for(int&v:b)in>>v;for(int x:b)for(int y:b)m.doubled[x][y]=true;}
  for(int i=0;i<m.rad;i++)for(int j=0;j<m.n;j++){int c;in>>c;m.base[j]+=c*pow3[i];}
  int rows[10][17]{};for(int i=0;i<m.r;i++)for(int j=0;j<m.n;j++)in>>rows[i][j];m.eval.resize(pow3[m.r]);
  for(int i=1;i<pow3[m.r];i++){int k=0;while(i/pow3[k]%3==0)k++;for(int j=0;j<m.n;j++)m.eval[i][j]=(m.eval[i-pow3[k]][j]+rows[k][j])%3;}
  m.go();total+=m.total;passed+=m.valid;cout<<m.shape<<' '<<m.mask<<' '<<m.negative<<' '<<m.r<<' '<<m.total<<' '<<m.valid<<'\n';
 }cout<<"classified "<<total<<" physically-possible "<<passed<<endl;
}
