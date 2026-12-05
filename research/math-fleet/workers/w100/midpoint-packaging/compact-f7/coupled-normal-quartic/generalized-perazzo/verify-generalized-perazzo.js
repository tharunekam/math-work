'use strict';

const zero=()=>new Map;
const constant=a=>a?new Map([['',BigInt(a)]]):zero();
const variable=i=>new Map([[String(i),1n]]);
const add=(...ps)=>{const out=zero();for(const p of ps)for(const [m,c] of p)out.set(m,(out.get(m)||0n)+c);for(const [m,c] of out)if(c===0n)out.delete(m);return out};
const scale=(a,p)=>new Map([...p].map(([m,c])=>[m,BigInt(a)*c]).filter(([,c])=>c));
const sub=(p,q)=>add(p,scale(-1,q));
const multiply=(p,q)=>{const out=zero();for(const [m,c] of p)for(const [n,d] of q){const ids=[...(m?m.split(','):[]),...(n?n.split(','):[])].map(Number).sort((a,b)=>a-b).join(',');out.set(ids,(out.get(ids)||0n)+c*d)}for(const [m,c] of out)if(!c)out.delete(m);return out};
let variableIndex=0,checkCount=0;
const sym=n=>{const a=Array.from({length:n},()=>Array(n));for(let i=0;i<n;i++)for(let j=i;j<n;j++)a[i][j]=a[j][i]=variable(variableIndex++);return a};
const skew=n=>{const a=Array.from({length:n},()=>Array.from({length:n},zero));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){a[i][j]=variable(variableIndex++);a[j][i]=scale(-1,a[i][j])}return a};
const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>constant(i===j?1:0)));
const mAdd=(...as)=>as[0].map((r,i)=>r.map((_,j)=>add(...as.map(a=>a[i][j]))));
const mScale=(k,a)=>a.map(row=>row.map(p=>scale(k,p)));
const mSub=(a,b)=>mAdd(a,mScale(-1,b));
const mMul=(a,b)=>a.map(row=>b[0].map((_,j)=>add(...row.map((v,k)=>multiply(v,b[k][j])))));
const commute=(a,b)=>mSub(mMul(a,b),mMul(b,a));
const anti=(a,b)=>mAdd(mMul(a,b),mMul(b,a));
const assertMatrix=(a,b)=>{for(let i=0;i<a.length;i++)for(let j=0;j<a[0].length;j++){if(sub(a[i][j],b[i][j]).size)throw Error('polynomial mismatch '+i+','+j);checkCount++}};
const dot=(a,b)=>add(...a.map((v,i)=>multiply(v,b[i])));
const vector=n=>Array.from({length:n},()=>variable(variableIndex++));
const vAdd=(...as)=>as[0].map((_,i)=>add(...as.map(a=>a[i])));
const vScale=(s,a)=>a.map(v=>multiply(s,v));
for(let n=1;n<=4;n++){
 const C=sym(n),S=sym(n),K=skew(n),I=eye(n),D=mAdd(S,K),Dt=mSub(S,K);
 const A4=mSub(mScale(3,anti(C,S)),mScale(4,commute(C,K)));
 const C2=mMul(C,C);
 const E4=mSub(mSub(mSub(mScale(20,mMul(mMul(C,S),C)),anti(C,A4)),mScale(4,mMul(C2,D))),mScale(4,mMul(Dt,C2)));
 assertMatrix(E4,mScale(-7,commute(C,commute(C,S))));
 const A=sym(n);
 const polar2=mSub(mSub(mScale(10,anti(C,S)),mScale(3,anti(C,S))),mAdd(mScale(4,A),mScale(4,mAdd(mMul(C,D),mMul(Dt,C)))));
 assertMatrix(polar2,mSub(mSub(mScale(3,anti(C,S)),mScale(4,commute(C,K))),mScale(4,A)));
 const lambda=variable(variableIndex++),L=mAdd(I.map(r=>r.map(p=>multiply(lambda,p))),K);
 const Ax2=mScale(3,I.map(r=>r.map(p=>multiply(lambda,p))));
 const P=sym(n),N=sym(n);
 const active2=mAdd(mScale(2,P),mScale(-2,N),mScale(-1,Ax2),mScale(12,L));
 assertMatrix(active2,mAdd(mScale(2,P),mScale(-2,N),mScale(9,I.map(r=>r.map(p=>multiply(lambda,p)))),mScale(12,K)));
 const q=vector(n*(n+1)/2),z=vector(n),r=vector(n),w=vector(n),t=vector(n),zr=vAdd(z,r);
 const first=add(scale(15,multiply(lambda,dot(q,q))),scale(10,dot(t,zr)),scale(10,multiply(lambda,dot(zr,zr))));
 const second=add(scale(8,multiply(lambda,dot(q,q))),dot(zr,vAdd(vScale(scale(10,lambda),z),vScale(constant(4),w),vScale(scale(8,lambda),r))));
 const actual=sub(first,second),expected=add(scale(7,multiply(lambda,dot(q,q))),scale(2,dot(zr,vAdd(vScale(lambda,r),vScale(constant(5),t),vScale(constant(-2),w)))));
 if(sub(actual,expected).size)throw Error('final scalar');
 checkCount++;
}
const result={dimensions:[1,2,3,4],symbolic_entry_checks:checkCount,status:'passed'};

function normalSystem(n,terms,prime=1009){
 const triples=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)triples.push([i,j,k]);
 const coord=terms instanceof Map?terms:new Map(terms.map(([t,a])=>[t.slice().sort((a,b)=>a-b).join(','),a]));
 const value=(i,j,k)=>coord.get([i,j,k].sort((a,b)=>a-b).join(','))||0;
 const cv=(x,y)=>Array.from({length:n},(_,i)=>{let s=0;for(let j=0;j<n;j++)for(let k=0;k<n;k++)s+=value(i,j,k)*x[j]*y[k];return s});
 const dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0);
 const add=(x,y)=>x.map((a,i)=>a+y[i]);
 const scale=(a,x)=>x.map(b=>a*b);
 function evaluate(x){
 const F=cv(x,x),cols=[];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const u=Array(n).fill(0),v=Array(n).fill(0);u[i]=x[j];v[i]=F[j];
 const uv=cv(u,x), A=add(add(scale(4,cv(x,uv)),scale(10,cv(x,v))),scale(-4,cv(u,F)));
 cols.push([...A,5*dot(v,F)-4*dot(uv,F)]);
 }
 for(const tr of triples){
 const target=tr.join(','),D=(x,y)=>Array.from({length:n},(_,i)=>{let s=0;for(let j=0;j<n;j++)for(let k=0;k<n;k++)if([i,j,k].sort((a,b)=>a-b).join(',')===target)s+=x[j]*y[k];return s});
 cols.push([...add(scale(2,cv(x,D(x,x))),scale(-4,D(x,F))),0]);
 }
 return Array.from({length:n+1},(_,i)=>cols.map(c=>c[i]));
 }
 const mod=x=>(x%prime+prime)%prime;
 const inv=x=>{let y=1;while(mod(x*y)!==1)y++;return y};
 const pivots=new Map,selected=[],keys=[];
 function process(x){
 for(const [component,row] of evaluate(x).entries()){
 let r=row.map(mod);
 for(let col=0;col<r.length;col++){
 if(!r[col])continue;
 if(pivots.has(col)){const a=r[col],b=pivots.get(col);r=r.map((v,i)=>mod(v-a*b[i]));}
 else{const a=inv(r[col]);r=r.map(v=>mod(v*a));pivots.set(col,r);selected.push(row);keys.push([x,component]);break;}
 }
 }
 }
 function kernel(){
 const width=n*n+triples.length,out=[];
 for(let j=0;j<width;j++)if(!pivots.has(j)){
 const v=Array(width).fill(0);v[j]=1;for(const [i,r] of [...pivots].sort((a,b)=>b[0]-a[0]))v[i]=mod(-dot(r,v));out.push(v);}
 return out;
 }
 return {evaluate,process,pivots,selected,keys,kernel,triples,n,prime};
}
function determinant(matrix){const a=matrix.map(r=>r.map(BigInt));let old=1n,sign=1n;for(let k=0;k<a.length-1;k++){let p=k;while(p<a.length&&!a[p][k])p++;if(p===a.length)return 0n;if(p!==k){[a[p],a[k]]=[a[k],a[p]];sign=-sign}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){const z=pivot*a[i][j]-a[i][k]*a[k][j];if(z%old)throw Error('division');a[i][j]=z/old}for(let i=k+1;i<a.length;i++)a[i][k]=0n;old=pivot}return sign*a.at(-1).at(-1)}
const system=normalSystem(5,[[[0,3,3],2],[[1,3,4],1],[[2,4,4],2]]);
let seed=723;
for(let attempt=0;attempt<100&&system.pivots.size<60;attempt++){
 const point=Array.from({length:5},()=>{seed=(seed*16807)%2147483647;return seed%5-2});
 system.process(point);
}
if(system.pivots.size!==60)throw Error('unexpected normal kernel');
if(!system.selected.every(row=>row.every(Number.isSafeInteger)))throw Error('non-exact matrix coefficient');
const exactDet=determinant(system.selected).toString();
if(exactDet!=="-53068727572523695953322943841871379835944780365968781397978305200978886858832866060900667583394517932866456610012316145486397440")throw Error('determinant mismatch');
const receipt={
 symbolic:result,
 rank_five:{rank:system.pivots.size,unknowns:60,prime:1009,determinant:exactDet,selected_rows:system.keys},
 status:'passed'
};
if(typeof module!=='undefined')module.exports=receipt;
if(typeof console!=='undefined')console.log(JSON.stringify(receipt));
