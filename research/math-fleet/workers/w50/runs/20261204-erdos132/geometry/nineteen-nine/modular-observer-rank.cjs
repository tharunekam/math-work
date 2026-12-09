'use strict';
const {mixedRows}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {project}=require('./moving-spectrum-slices.cjs');
const frames=new WeakMap();

function integerGcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function exactProjection(base){
 const {basis,Ufree}=base;let denominator=1n;
 for(let i=0;i<basis.length;i++)if(basis[i]){
  const pivot=basis[i][i],m=pivot<0n?-pivot:pivot;
  denominator=denominator/integerGcd(denominator,m)*m;
  for(let j=0;j<basis.length;j++)if(j!==i&&basis[j]&&basis[i][j])throw Error('anchor basis is not reduced');
 }
 return basis.map((row,k)=>row?Ufree.map(j=>-row[j]*(denominator/row[k])):Ufree.map(j=>j===k?denominator:0n));
}
function applyProjection(row,matrix){
 const out=Array(matrix[0].length).fill(0n);
 for(let k=0;k<row.length;k++)if(row[k]){const a=BigInt(row[k]);for(let j=0;j<out.length;j++)if(matrix[k][j])out[j]+=a*matrix[k][j];}
 let divisor=0n;for(const x of out){divisor=integerGcd(divisor,x);if(divisor===1n)break;}
 if(!divisor)return out;if(out.find(x=>x)<0n)divisor=-divisor;return out.map(x=>x/divisor);
}

function frame(state){
 if(frames.has(state))return frames.get(state);
 const base=state.cell,free=base.Ufree,exact=exactProjection(base);
 for(const p of [1009,1013,1019,1021,1031]){
  const P=BigInt(p),mod=x=>Number((x%P+P)%P);
  if(base.basis.some((row,i)=>row&&mod(row[i])===0))continue;
  const inv=new Uint16Array(p);inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
  const projection=base.basis.map((row,k)=>{
   if(!row)return free.map(j=>j===k?1:0);
   const u=inv[mod(row[k])];return free.map(j=>(p-mod(row[j])*u%p)%p);
  });
  const result={p,inv,projection,exact,dimension:free.length};frames.set(state,result);return result;
 }
 frames.set(state,null);return null;
}
function independentRows(state,rows){
 const F=frame(state);
 if(!F)return {rows:rows.map(row=>project(row,state.cell.basis,state.cell.Ufree)).filter(row=>row.some(Boolean))};
 const {p,inv,projection,dimension:n}=F;
 if(!n)return {empty:true,prime:p};
 const selected=[],basis=Array(n);
 for(const row of rows){
  const reduced=new Float64Array(n);
  for(let k=0;k<row.length;k++)if(row[k])for(let j=0;j<n;j++)reduced[j]+=row[k]*projection[k][j];
  const r=Uint16Array.from(reduced,x=>(x%p+p)%p);
  for(let i=0;i<n;i++)if(r[i]){
   if(!basis[i]){const u=inv[r[i]];for(let j=i;j<n;j++)r[j]=r[j]*u%p;basis[i]=r;selected.push(row);break;}
   const u=r[i],v=basis[i];for(let j=i;j<n;j++)r[j]=(r[j]+p*p-u*v[j])%p;
  }
  if(selected.length===n)return {empty:true,prime:p};
 }
 return {rows:selected.map(row=>applyProjection(row,F.exact)).filter(row=>row.some(Boolean)),prime:p};
}
function independentObserverRows(state,pins,spokes){
 const word=[];for(let i=0;i<pins.length;i++){
  for(let j=i+1;j<pins.length;j++)word.push(state.A[pins[i]][pins[j]]);
  word.push(spokes[i]);
 }
 return independentRows(state,mixedRows(word,pins.length+1,true,state.q));
}
module.exports={independentRows,independentObserverRows};
