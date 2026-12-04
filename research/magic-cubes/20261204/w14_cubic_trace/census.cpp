#define main sieve_original_main
#include "../highrank_after8/cubic_traces.cpp"
#undef main
#include <map>
#include <cstdlib>
#include <string>
using namespace std;
struct Col {Triple xyz; int w; Triple img;int label;};
using Trace=array<int,6>;
using Eisen=array<int,5>; // L + rho L, U + rho U, flex
using Sym=array<Eisen,3>;
struct Seed {Triple xyz; int w; Sym sym;};
vector<Seed> seeds(const Specialization &s){
    const int p=s.f.p;
    int om=2;while(om<p&&ipow(om,3,p)!=1)++om;
    assert(om<p);
    vector<Seed> out;
    for(int row=0;row<3;row++)for(int a=0;a<(row==2?1:3);a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
        int e[]={a,b,c};Seed P;P.w=int(row<2);
        for(int k=0;k<3;k++)P.xyz[k]=ipow(om,e[k],p)*(P.w?s.raw[k][row]:1)%p;
        for(int k=0;k<3;k++){
            auto [i,j]=axes[k]; int d=(e[i]+e[j])%3;Eisen v{};
            if(row<2){v[2*row]=(d==0)-(d==2);v[2*row+1]=(d==1)-(d==2);}
            v[4]=mod(e[i]-e[j],3);P.sym[k]=v;
        }
        out.push_back(P);
    }
    return out;
}
vector<Col> columns(const Specialization& s,const Field& F,const vector<Seed>& seed){
    vector<Col> out;auto put=[&](Triple z,int w){
        Triple t1={F.fr[z[0]],F.fr[z[1]],F.fr[z[2]]};
        if(F.k>1&&(t1==z||t1<z))return;
        if(F.k==3&&Triple{F.fr[t1[0]],F.fr[t1[1]],F.fr[t1[2]]}<z)return;
        int label=-1;
        if(F.k==1)for(int i=0;i<(int)seed.size();i++)if(z==seed[i].xyz&&w==seed[i].w){
            if(label!=-1)throw domain_error("colliding old points");
            label=i;
        }
        out.push_back({z,w,s.image(F,z,w),label});
    };
    for(int h=0;h<F.q;h++){
        int j3=F.add(F.cu[h],s.gaps[0]),k3=F.add(F.cu[h],s.gaps[1]);
        for(int i=0;i<F.nroots[j3];i++)for(int j=0;j<F.nroots[k3];j++)put({h,F.roots[j3][i],F.roots[k3][j]},1);
    }
    for(int i=0;i<F.nroots[1];i++)for(int j=0;j<F.nroots[1];j++)put({1,F.roots[1][i],F.roots[1][j]},0);
    return out;
}
Triple reduced(const Specialization& s,Trace tr){
    Triple out;
    for(int k=0;k<3;k++){
        auto [i,j]=axes[k];const Curve&E=s.curves[k];int v=0;
        for(int t=0;t<2;t++)
            v=E.sum(v,E.times(E.index(fer(s.f,s.raw[i][t],s.raw[j][t],1,s.gaps[k])),tr[2*k+t]));
        out[k]=v;
    }return out;
}
bool generic(const vector<Seed>& seed,Triple ids,Trace tr){
    for(int l:ids)if(l<0)return false;
    for(int k=0;k<3;k++){
        Eisen v{};for(int l:ids)for(int t=0;t<5;t++)v[t]+=seed[l].sym[k][t];
        if(v[0]!=tr[2*k]||v[1]||v[2]!=tr[2*k+1]||v[3]||v[4]%3)return false;
    }return true;
}
Triple jet(const Seed& S,int j,int p){
    auto [h,m,k]=S.xyz;
    if(j==0)return {k*k%p,m*m%p,h*h%p};
    if(!S.w)return {};
    assert(h&&m&&k);
    auto e=[&](int l){
        int ih=ipow(l,p-2,p),r=h*ih%p;
        if(j==1)return 2*h*r%p;
        return mod(2*r-ipow(r,4,p),p);
    };
    return {e(k),e(m),e(h)};
}
int jet_rank(const vector<Seed>& seed,Triple ids,int p){
    Triple M[3];for(int i=0;i<3;i++){
        int j=0;for(int k=0;k<i;k++)j+=(ids[k]==ids[i]);M[i]=jet(seed[ids[i]],j,p);
    }
    int r=0;
    for(int c=0;c<3&&r<3;c++){
        int i=r;while(i<3&&!M[i][c])i++;if(i==3)continue;
        swap(M[r],M[i]);
        for(int j=r+1;j<3;j++){
            int z=M[j][c]*ipow(M[r][c],p-2,p)%p;
            for(int k=c;k<3;k++)M[j][k]=mod(M[j][k]-z*M[r][k],p);
        }r++;
    }
    return r;
}
int det(Triple a,Triple b,Triple c,int p){
    return mod(a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]),p);
}
// Certifies a rank-two symbolic identity of Gauss vectors, without specializing u.
bool generic_singular(Triple ids){
    for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(ids[i]==ids[j])return ids[i]>=54;
    int e[3][3],row[3];for(int i=0;i<3;i++){
        int a=ids[i];row[i]=a/27;a%=27;e[i][2]=a%3;e[i][1]=(a/3)%3;e[i][0]=a/9;
    }
    for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(row[i]==row[j]){
        int d=mod(e[i][0]-e[j][0],3);if(d==mod(e[i][1]-e[j][1],3)&&d==mod(e[i][2]-e[j][2],3))return true;
    }
    if(row[0]!=row[1]||row[1]!=row[2])return false;
    for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        int d=mod(e[0][i]-e[0][j],3);if(d==mod(e[1][i]-e[1][j],3)&&d==mod(e[2][i]-e[2][j],3))return true;
    }
    return false;
}
int fold(const Specialization& s,const vector<Seed>& seed,Triple ids){
    if(!generic_singular(ids))return 0;
    int p=s.f.p;Triple v[3],q[3];
    for(int i=0;i<3;i++){
        const Seed&P=seed[ids[i]];auto [h,j,k]=P.xyz;
        v[i]=jet(P,0,p);q[i]={};
        if(P.w){
            q[i]=jet(P,1,p);
            for(int &c:q[i])c=c*j%p*j%p*k%p*k%p;
        }
    }
    for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(ids[i]==ids[j]){
        if(seed[ids[i]].w)return 0;
        int k=3-i-j;const Triple& a=v[i];Triple cur={a[0]*s.gaps[0]%p,a[1]*s.gaps[1]%p,a[2]*((s.gaps[0]+s.gaps[1])%p)%p};
        return det(a,v[k],cur,p);
    }
    Triple n{};
    for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        for(int l=0;l<3;l++)n[l]=mod(v[(l+1)%3][i]*v[(l+2)%3][j]-v[(l+1)%3][j]*v[(l+2)%3][i],p);
        if(n!=Triple{})goto found;
    }
    return 0;
    found:Triple cur{};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)cur[j]=(cur[j]+n[i]*n[i]%p*q[i][j])%p;
    for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(int d=det(v[i],v[j],cur,p))return d;
    return 0;
}
using Mat=array<Triple,3>;
Triple solve(Mat M,Triple b,int p){
    // The columns of M are tangent vectors, use two columns with an invertible minor.
    for(int a=0;a<3;a++)for(int h=0;h<a;h++)for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        int d=mod(M[a][i]*M[h][j]-M[a][j]*M[h][i],p);if(!d)continue;
        Triple m{};int g=ipow(d,p-2,p);
        m[a]=mod((b[i]*M[h][j]-b[j]*M[h][i])*g,p);m[h]=mod((M[a][i]*b[j]-M[a][j]*b[i])*g,p);
        for(int k=0;k<3;k++)assert(mod(M[a][k]*m[a]+M[h][k]*m[h]-b[k],p)==0);
        return m;
    }throw logic_error("expected rank two");
}
bool triple_orbit(Triple ids){
    if(ids[0]/27!=ids[1]/27||ids[1]/27!=ids[2]/27||ids[0]>=54)return false;
    Triple d;for(int k=0,g=1;k<3;k++,g*=3){
        int a=ids[0]/g%3,b=ids[1]/g%3,c=ids[2]/g%3;
        d[k]=mod(b-a,3);if(!d[k]||d[k]!=mod(c-b,3))return false;
    }return d[0]!=d[1]||d[1]!=d[2];
}
int cube_contact(const Specialization& s,const vector<Seed>& seed,Triple ids){
    if(!triple_orbit(ids))return 0;
    int p=s.f.p;const Field& F=s.f;
    Mat M,A,B;
    for(int i=0;i<3;i++){
        auto [h,j,k]=seed[ids[i]].xyz;
        auto series=[&](int r){
            int ir=F.div(1,r),r0=ipow(ir,2,p),r3=ipow(ir,3,p),h2=ipow(h,2,p);
            int r1=mod(-2*h2*r3,p),r2=mod(-2*h*r3+5*ipow(h2*r3%p,2,p),p);
            return Triple{r0,F.mul(r0,r1),F.mul(r0,r2)};
        };
        auto a=series(j),b=series(k);
        int c=F.mul(a[0],b[0]),cp=mod(a[1]*b[0]+a[0]*b[1],p),cpp=mod(a[2]*b[0]+a[1]*b[1]+a[0]*b[2],p);
        M[i]={a[0],b[0],mod(h*h*c,p)};
        A[i]={a[1],b[1],mod(2*h*c+h*h*cp,p)};
        B[i]={a[2],b[2],mod(c+2*h*cp+h*h*cpp,p)};
        for(int k=0;k<3;k++){A[i][k]=F.div(A[i][k],2);B[i][k]=F.div(B[i][k],3);}
    }
    Triple n{},cur{};
    for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        for(int l=0;l<3;l++)n[l]=mod(M[(l+1)%3][i]*M[(l+2)%3][j]-M[(l+1)%3][j]*M[(l+2)%3][i],p);
        if(n!=Triple{})goto found;
    }return 0;
    found:for(int i=0;i<3;i++)for(int k=0;k<3;k++)cur[k]=mod(cur[k]-n[i]*n[i]%p*A[i][k],p);
    Triple m=solve(M,cur,p);cur={};
    for(int i=0;i<3;i++)for(int k=0;k<3;k++)cur[k]=mod(cur[k]+ipow(n[i],3,p)*B[i][k]+2*n[i]*m[i]*A[i][k],p);
    for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(int d=det(M[i],M[j],cur,p))return d;
    return 0;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream is(argv[1]);string head;getline(is,head);
    vector<Trace> tv;Trace t;while(is>>t[0]>>t[1]>>t[2]>>t[3]>>t[4]>>t[5]){
        int zz=0;for(int k=0;k<3;k++)zz+=(!t[2*k]&&!t[2*k+1]);if(zz<2)tv.push_back(t);
    }
    int p=stoi(argv[2]);if(p%3!=1||!prime(p))return 2;Field f(p,1),f2(p,2),f3(p,3);
    for(int u=0;u<p;u++)try{
        Specialization s(f,u);auto V=seeds(s);auto C=columns(s,f,V),C2=columns(s,f2,V),C3=columns(s,f3,V);
        map<Triple,vector<int>> targets;for(int i=0;i<(int)tv.size();i++)targets[reduced(s,tv[i])].push_back(i);
        vector<array<int,8>> stats(tv.size()); // unknown deg3, mixed, rational nonold, old ranks 1,2,3
        for(auto &q:C3){auto it=targets.find(q.img);if(it!=targets.end())for(int t:it->second)stats[t][0]++;}
        for(int i=0;i<(int)C.size();i++){
            for(auto &q:C2){auto it=targets.find(s.add3(C[i].img,q.img));if(it!=targets.end())for(int t:it->second)stats[t][1]++;}
            for(int j=0;j<=i;j++){
                auto pair=s.add3(C[i].img,C[j].img);
                for(int k=0;k<=j;k++){
                    auto it=targets.find(s.add3(pair,C[k].img));if(it==targets.end())continue;
                    Triple ids={C[i].label,C[j].label,C[k].label};
                    for(int t:it->second){
                        int bin=2;if(generic(V,ids,tv[t]))bin+=jet_rank(V,ids,p);
                        int obstruction = 0;
                        if(bin==4 && (obstruction=fold(s,V,ids)))bin=6;
                        if(bin==4 && (obstruction=cube_contact(s,V,ids)))bin=7;
                        stats[t][bin]++;
                        if(bin>=6 && getenv("CUBIC_CONTACTS")){
                            cerr<<p<<" "<<u<<" "<<t;
                            for(int l:ids)cerr<<" "<<l;
                            cerr<<" "<<bin-4<<" "<<obstruction<<"\n";
                        }
                    }
                }
            }
        }
        for(int t=0;t<(int)tv.size();t++){
            cout<<p<<" "<<u<<" "<<t;for(int a:stats[t])cout<<" "<<a;cout<<"\n";
        }
    }catch(const domain_error&){}
}
