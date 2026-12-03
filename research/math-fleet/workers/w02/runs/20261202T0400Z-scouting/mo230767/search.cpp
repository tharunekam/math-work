#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;

struct Field {
    int p,d,Q;
    vector<int>pw,logarithm,exponent,primeExp;
    vector<char> primitive;
    explicit Field(int base,int degree):p(base),d(degree),pw(d+1,1) {
        for(int i=1;i<=d;i++) pw[i]=p*pw[i-1];
        Q=pw[d]; logarithm.resize(Q,-1); exponent.resize(Q-1);
        int modulus=0;
        for(int c=1;c<Q;c++) {
            if(c%p==0) continue;
            vector<int> reduction(p);
            for(int i=1;i<p;i++) reduction[i]=scale(c,p-i);
            int a=1,k=0;
            do {
                exponent[k]=a;
                a=add(a*p%Q,reduction[a/pw[d-1]]);
                k++;
            }while(a!=1 && k<Q-1);
            if(k==Q-1 && a==1) { modulus=c;break; }
        }
        if(!modulus) throw runtime_error("no primitive polynomial found");
        primitive.assign(Q-1,false);
        for(int i=0;i<Q-1;i++) {
            logarithm[exponent[i]]=i;
            if(gcd(i,Q-1)==1) { primitive[i]=true;primeExp.push_back(i); }
        }
        cout<<" primitive modulus x^"<<d<<"+"<<modulus<<" (base "<<p<<" encoding); ";
    }
    int add(int a,int b)const {
        if(p==2)return a^b;
        if(!b || !a)return a+b;
        int res=0,i=0;while(a||b){res+=pw[i]*((a%p+b%p)%p);a/=p;b/=p;i++;}
        return res;
    }
    int scale(int a,int k)const {
        if(k==0||a==0)return 0;
        if(k==1)return a;
        int res=0,i=0;while(a){res+=pw[i]*((a%p*k)%p);a/=p;i++;} return res;
    }
    int multiply_exp(int a,long long k)const {return a?exponent[(logarithm[a]+k)%(Q-1)]:0;}
    bool primitive_ratio(int a,int b)const {
        return primitive[(logarithm[a]-logarithm[b]+Q-1)%(Q-1)];
    }
    bool independent(const vector<int>&basis,int m,int t)const{
        vector<int> echelon(d,0);
        for(int j=0;j<m;j++) for(auto b:basis) {
            int v=multiply_exp(b,(long long)t*j);
            for(int k=d-1;k>=0 && v;k--){
                int digit=v/pw[k]%p;
                if(!digit)continue;
                if(echelon[k])v=add(v,scale(echelon[k],p-digit));
                else {
                    int inv=1;while(inv*digit%p!=1)inv++;
                    echelon[k]=scale(v,inv);break;
                }
            }
            if(!v)return false;
        }
        return true;
    }
};
struct Search {
    Field f;
    int n,m;
    unsigned long long extended=0,ratiofree=0,fullysplit=0,nonstandard=0;
    Search(int p,int dim,int mult):f(p,dim*mult),n(dim),m(mult){}
    void visit(vector<int>&basis,vector<int>&pivots,const vector<int>&subspace) {
        if((int)basis.size()==n){
            ratiofree++;
            if(m>2) for(int t:f.primeExp)if(!f.independent(basis,m,t))return;
            fullysplit++;
            bool standard=true;int stride=(f.Q-1)/(f.pw[n]-1);
            for(int v:basis)if(f.logarithm[v]%stride!=0)standard=false;
            if(!standard){nonstandard++;cout<<"COUNTEREXAMPLE basis";for(int v:basis)cout<<" "<<v;cout<<endl;}
            return;
        }
        int maxpivot=f.d-(n-(int)basis.size());
        for(int pivot=pivots.back()+1;pivot<=maxpivot;pivot++) {
            for(int u=f.pw[pivot];u<2*f.pw[pivot];u++){
                bool reduced=true;for(int j:pivots)if(u/f.pw[j]%f.p!=0)reduced=false;
                if(!reduced)continue;
                extended++;
                vector<int> enlarged=subspace;
                bool ok=true;
                for(int k=1;ok && k<f.p;k++)for(int v:subspace){
                    int x=f.add(f.scale(u,k),v);
                    for(int w:enlarged)if(w && f.primitive_ratio(x,w)){ok=false;break;}
                    if(!ok)break;
                    enlarged.push_back(x);
                }
                if(ok){basis.push_back(u);pivots.push_back(pivot);visit(basis,pivots,enlarged);basis.pop_back();pivots.pop_back();}
            }
        }
    }
    void run(){
        vector<int>b{1},pv{0},w(f.p);iota(w.begin(),w.end(),0);
        visit(b,pv,w);
        cout<<"extensions "<<extended<<" ratio_free "<<ratiofree<<" all_primitive_split "<<fullysplit<<" nonstandard "<<nonstandard<<endl;
    }
};
int main(int argc,char**argv){if(argc!=4)return 2;int p=atoi(argv[1]),n=atoi(argv[2]),m=atoi(argv[3]);cout<<"q="<<p<<" n="<<n<<" m="<<m<<" ";Search(p,n,m).run();}
