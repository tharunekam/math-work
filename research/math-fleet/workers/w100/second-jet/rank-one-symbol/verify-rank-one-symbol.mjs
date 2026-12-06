// Verify the real rank-one symbol and its coefficient identities on exact integer tensors.
const base=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0), add=(a,b,r=1)=>a.map((x,i)=>x+r*b[i]), mul=(a,r)=>a.map(x=>r*x);
const k3=(i,j,k)=>[i,j,k].sort((a,b)=>a-b).join(',');
const eq=(a,b)=>a.length===b.length && a.every((x,i)=>Number.isSafeInteger(x)&&x===b[i]);
function need(v,name) { if(!v)throw Error(name); }
function rank(M,p=1009){const A=M.map(r=>r.map(a=>(a%p+p)%p));const piv=[];for(let j=0;j<A[0].length;j++){const k=piv.length,i=A.findIndex((r,h)=>h>=k&&r[j]);if(i<0)continue;[A[k],A[i]]=[A[i],A[k]];piv.push(j);const v=A[k][j];for(let t=k+1;t<A.length;t++){const q=A[t][j];if(!q)continue;for(let h=j;h<A[t].length;h++)A[t][h]=((A[t][h]*v-q*A[k][h])%p+p)%p}}return piv.length}
function example(n,name,data,radical) {
 const I=base(n,i=>i), unit=i=>I.map(j=>+(i===j)), a=unit(0);
 const entries=new Map(data.map(([i,j,k,c])=>[k3(i,j,k),c]));
 const C=(i,j,k)=>entries.get(k3(i,j,k))||0;
 const idx=[];for(const i of I)for(const j of I)for(const l of I)if(i<=j&&j<=l)idx.push(k3(i,j,l));
 const rows=new Map();
 for(const i of I)for(const x of I)for(const y of I)for(const z of I)for(const w of I){
   const key=i+':'+[x,y,z,w].sort().join(','), row=rows.get(key)||Array(idx.length).fill(0);
   for(const h of I) {
     if(y===0)row[idx.indexOf(k3(h,z,w))]+=2*C(i,x,h);
     if(h===0)row[idx.indexOf(k3(i,x,y))]+=5*C(h,z,w);
     if(x===0)row[idx.indexOf(k3(i,y,h))]-=4*C(h,z,w);
   }
   rows.set(key,row);
 }
 const nker=radical*(radical+1)*(radical+2)/6,actual=rank([...rows.values()]);
 need(actual===idx.length-nker,name);
 return {name,dimension:n,columns:idx.length,rank_mod_1009:actual,expected_kernel:nker};
}
function coefficients(n,seed) {
 const I=base(n,i=>i),a=I.map(i=>+(i===0)),v=I.map(i=>(i+seed*i+3*seed+7)%7-3),h=I.map(i=>(3*seed+i*i+3)%7-3);
 const S=(p,i,j,k)=>{const [x,y,z]=[i,j,k].sort((a,b)=>a-b);return (p*13+x*seed+5*y*y+11*z+7*seed)%13-6;};
 // Here theta(F)=theta*h, so 2 C_0=(a h^T+h a^T); doubling h avoids fractions.
 const H=mul(h,2), C=(i,j,k)=>{const [x,y,z]=[i,j,k].sort((a,b)=>a-b);
   return x===0 ? ((y===0?h[z]:0)+(z===0?h[y]:0)) : S(3,x,y,z);};
 const D=(i,j,k)=>S(1,i,j,k);
 const apply=(T,x,y)=>I.map(i=>I.reduce((r,j)=>r+I.reduce((t,k)=>t+T(i,j,k)*x[j]*y[k],0),0));
 const F=apply(C,v,v),G=apply(D,v,v),p=dot(v,G),hv=dot(H,v),theta=v[0];
 need(F[0]===theta*hv,'quadratic factor omega');
 const reduced=add(add(mul(apply(C,v,G),2),G,5*hv),apply(D,v,F),-4);
 function paired(x) {
   const f=apply(C,x,x),g=apply(D,x,x);
   return 5*dot(H,x)*dot(x,g)-2*dot(f,g);
 }
 const grad=I.map(i=>{const e=I.map(j=>+(j===i)),t=s=>paired(add(v,e,s));
   const value=8*(t(1)-t(-1))-(t(2)-t(-2));
   need(Number.isSafeInteger(value)&&value%12===0,'derivative');return value/12;});
 need(eq(add(reduced,grad,-1),add(add(mul(apply(C,v,G),6),G,-10*hv),H,-5*p)),'gradient elimination');
 // Test the preliminary obstruction for p=3 theta^2 ell without the divisibility condition.
 const R=(i,j,k)=>S(7,i,j,k),l=h,Lv=dot(l,v),f=apply(R,v,v),q=f[0];
 const DD=(x,y)=>add(mul(l,x[0]*y[0]),a,x[0]*dot(l,y)+y[0]*dot(l,x));
 const g=DD(v,v);
 const raw=add(add(mul(apply(R,v,g),2*theta),g,5*q),DD(v,f),-4*theta);
 const expr=add(add(add(mul(apply(R,a,v),4*theta*Lv),apply(R,l,v),2*theta*theta),
            a,6*Lv*q-4*theta*dot(l,f)),l,theta*q);
 need(eq(raw,mul(expr,theta)),'preliminary polar specialization');
 return 3;
}
const diag=n=>base(n,i=>[i,i,i,i+1]);
const cases=[
 example(3,'nondivisible polar',diag(3).concat([[0,1,1,1]]),0),
 example(4,'axial polar',diag(4),0),
 example(4,'orthogonal linear cofactor',[[0,0,1,1],[1,1,1,2],[2,2,2,3],[3,3,3,4]],0),
 example(4,'mixed linear cofactor',diag(4).concat([[0,0,1,2]]),0),
 example(4,'alpha in one-dimensional radical',diag(4).slice(1),1),
 example(5,'alpha in a two-dimensional radical',diag(5).slice(2),2),
 example(3,'zero cubic',[],3)];
let checks=0;for(let n=2;n<=5;n++)for(let seed=0;seed<17;seed++)checks+=coefficients(n,seed);
console.log(JSON.stringify({cases,coefficient_checks:checks},null,2));
