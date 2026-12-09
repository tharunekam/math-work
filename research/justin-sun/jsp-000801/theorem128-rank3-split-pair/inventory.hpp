// Exhaustive inventory of rational planes in Q^4, with signed-permutation symmetry.
using P=array<int,6>; using Q=array<int,4>;
int pos(int i,int j){assert(i<j);return i*3-i*(i-1)/2+j-i-1;}
int at(P p,int i,int j){return i==j?0:i<j?p[pos(i,j)]:-p[pos(j,i)];}
template<size_t N> array<int,N> norm(array<int,N> a){int g=0;for(int x:a)g=gcd(g,abs(x));if(g)for(int&x:a)x/=g;for(int x:a)if(x){if(x<0)for(int&y:a)y=-y;break;}return a;}
P wedge(Q a,Q b){P p{};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)p[pos(i,j)]=a[i]*b[j]-a[j]*b[i];return norm(p);}
P transform(P p,Q perm,int mask){P q{};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)q[pos(i,j)]=at(p,perm[i],perm[j])*(((mask>>i^mask>>j)&1)?-1:1);return norm(q);}
P canonplane(P p){P best=p;Q perm{0,1,2,3};do{for(int m=0;m<8;m++)best=min(best,transform(p,perm,m));}while(next_permutation(perm.begin(),perm.end()));return best;}
set<Q> rows(){set<Q> r;for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++)for(int d=-3;d<=3;d++){Q q=norm(Q{a,b,c,d});if(q!=Q{}&&accumulate(q.begin(),q.end(),0)%2==0)r.insert(q);}return r;}
set<P> inventory(){auto rr=rows();set<P> raw,ans;
#ifdef INDEPENDENT
for(Q a:rr)for(Q b:rr)if(a<b){P p=wedge(a,b);if(p!=P{})raw.insert(p);}
while(!raw.empty()){P p=*raw.begin();ans.insert(canonplane(p));Q perm{0,1,2,3};do{for(int m=0;m<8;m++)raw.erase(transform(p,perm,m));}while(next_permutation(perm.begin(),perm.end()));}
#else
for(Q a:rr)if(is_sorted(a.begin(),a.end())&&a[0]>=0)for(Q b:rr){P p=wedge(a,b);if(p!=P{})raw.insert(p);}
for(P p:raw)ans.insert(canonplane(p));
#endif
return ans;}
using V=array<int,3>;
V img(P p,int t,Q x){int u=-1,v=-1;
#ifdef INDEPENDENT
for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(at(p,i,j)){u=i;v=j;}
#else
for(int i=0;i<4&&u<0;i++)for(int j=i+1;j<4;j++)if(at(p,i,j)){u=i;v=j;break;}
#endif
assert(u>=0);V z{t,0,0};int k=1;for(int i=0;i<4;i++)if(i!=u&&i!=v)z[k++]=at(p,u,v)*x[i]-at(p,u,i)*x[v]+at(p,v,i)*x[u];return z;}
