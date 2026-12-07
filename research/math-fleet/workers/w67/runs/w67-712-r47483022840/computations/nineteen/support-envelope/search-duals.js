function simplex(cs,c){
 const m=cs.length,n=c.length,P=m+n,w=P+1,T=Array.from({length:m+1},()=>new Float64Array(w)),base=[];
 for(let i=0;i<m;i++){for(let j=0;j<n;j++)T[i][j]=cs[i].a[j];T[i][i+n]=1;T[i][P]=cs[i].b;base[i]=n+i;}for(let j=0;j<n;j++)T[m][j]=-c[j];
 for(let step=0;step<10000;step++){let p=-1;for(let j=0;j<P;j++)if(T[m][j]<-1e-8){p=j;break;}if(p<0)return {val:T[m][P],dual:cs.flatMap((q,i)=>T[m][n+i]>1e-9?[[i,T[m][n+i]]]:[])};let r=-1,minimum=Infinity;for(let i=0;i<m;i++)if(T[i][p]>1e-9){let q=T[i][P]/T[i][p];if(q<minimum-1e-8||Math.abs(q-minimum)<1e-8&&(r<0||base[i]<base[r])){r=i;minimum=q;}}if(r<0)throw Error('unbounded');const pivot=T[r][p];for(let j=0;j<=P;j++)T[r][j]/=pivot;for(let i=0;i<=m;i++)if(i!==r&&Math.abs(T[i][p])>1e-10){const f=T[i][p];for(let j=0;j<=P;j++)T[i][j]-=f*T[r][j];}base[r]=p;
 }throw Error('pivot limit');
}
function GCD(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c;}return a;}
function rational(x){let a=0,b=1,c=1,d=0,y=x;for(let i=0;i<30;i++){const k=Math.floor(y),p=k*c+a,q=k*d+b;if(Math.abs(x-p/q)<1e-11)return [BigInt(p),BigInt(q)];[a,b,c,d]=[c,d,p,q];y=1/(y-k);}throw Error('fraction');}
function markedBound(n,K,database){const ex=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486,574],choose2=x=>x*(x-1)/2,choose3=x=>x*(x-1)*(x-2)/6;
 const coef=(o,r,z)=>[choose3(o),choose2(o)*r,o*choose2(r),choose3(r),z*o*r,z*choose2(r)],target=coef(K,n-1-K,1),cs=[];
 for(let j=0;j<6;j++){let a=Array(6).fill(0);a[j]=1;cs.push({tag:'orbit'+j,a,b:1});}
 for(let z=0;z<=1;z++)for(let o=0;o<=K;o++)for(let r=0;r<=n-1-K;r++){let size=z+o+r;if(size<4||(size===n&&z&&o===K))continue;let cap=ex[size];if(z){for(let i=1;i<=o;i++)if(database[size]?.[i]!==undefined)cap=Math.min(cap,database[size][i]);cap=Math.min(cap,ex[size-1]+choose2(size-1)-choose2(o));}const a=coef(o,r,z);if(cap<a.reduce((s,x)=>s+x,0))cs.push({tag:[o,r,z],a,b:cap});}
 const q=simplex(cs,target),D=q.dual.map(([i,x])=>[i,...rational(x)]);let den=1n;for(const [,p,z] of D)den=den/GCD(den,z)*z;const rhs=D.reduce((v,[i,p,z])=>v+BigInt(cs[i].b)*p*(den/z),0n),weights=D.map(([i,p,z])=>p*(den/z));for(let j=0;j<6;j++){const lhs=D.reduce((v,[i],b)=>v+BigInt(cs[i].a[j])*weights[b],0n);if(lhs<BigInt(target[j])*den)throw Error('inexact bound');}return {n,K,cap:Number(rhs/den),rhs:String(rhs),den:String(den),dual:D.map(([i,p,q])=>({tag:cs[i].tag,a:cs[i].a,b:cs[i].b,num:String(p),den:String(q)}))};
}