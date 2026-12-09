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

function cachedObserverRows(state,pins,spokes){
 const F=frame(state);
 if(!F)return independentObserverRows(state,pins,spokes);
 const dimension=F.dimension;
 if(!dimension)return {empty:true,prime:F.p};
 if(!F.cubicProducts){
  const q=state.q,positions=Array.from({length:q},()=>Array.from({length:q},()=>Array(q)));let monomials=0;
  for(let a=0;a<q;a++)for(let b=a;b<q;b++)for(let c=b;c<q;c++){
   for(const [i,j,k]of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])positions[i][j][k]=monomials;
   monomials++;
  }
  F.cubicProducts={forms:[],formIds:new Map(),products:new Map(),positions,monomials,radix:2*(q+1)**3};
 }
 const cache=F.cubicProducts,q=state.q,p=F.p;
 function formId(values){
  const key=values.join(',');if(cache.formIds.has(key))return cache.formIds.get(key);
  const id=cache.forms.length;if(id>=cache.radix)throw Error('too many Gram linear forms');
  cache.forms.push(values);cache.formIds.set(key,id);return id;
 }
 function product(i,j,k){
  if(i>j)[i,j]=[j,i];if(j>k)[j,k]=[k,j];if(i>j)[i,j]=[j,i];
  const key=(i*cache.radix+j)*cache.radix+k;if(cache.products.has(key))return cache.products.get(key);
  const A=cache.forms[i],B=cache.forms[j],C=cache.forms[k],raw=new Int16Array(cache.monomials);
  for(let a=0;a<q;a++)if(A[a])for(let b=0;b<q;b++)if(B[b])for(let c=0;c<q;c++)if(C[c])raw[cache.positions[a][b][c]]+=A[a]*B[b]*C[c];
  const sums=new Float64Array(dimension);
  for(let a=0;a<raw.length;a++)if(raw[a])for(let b=0;b<dimension;b++)sums[b]+=raw[a]*F.projection[a][b];
  const projected=Uint16Array.from(sums,x=>(x%p+p)%p),result={raw,projected};cache.products.set(key,result);return result;
 }

 const n=pins.length+1,last=n-1;
 const D=pins.map((i,h)=>[...pins.map(j=>state.A[i][j]+1),spokes[h]+1]);D.push([...spokes.map(c=>c+1),0]);
 const G=D.map((row,i)=>row.map((d,j)=>formId(Array.from({length:q},(_,a)=>(D[0][i]>a)+(D[0][j]>a)-(d>a)))));
 const triples=[];for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples.push([a,b,c]);
 const basis=Array(dimension),selected=[];
 for(let h=0;h<triples.length;h++){
  const [a,b,c]=triples[h];
  for(let t=0;t<=h;t++){
   const [d,e,f]=triples[t];if(c!==last&&f!==last)continue;
   const terms=[product(G[a][d],G[b][e],G[c][f]),product(G[a][e],G[b][f],G[c][d]),product(G[a][f],G[b][d],G[c][e]),product(G[a][d],G[b][f],G[c][e]),product(G[a][f],G[b][e],G[c][d]),product(G[a][e],G[b][d],G[c][f])];
   const row=Uint16Array.from({length:dimension},(_,j)=>(terms[0].projected[j]+terms[1].projected[j]+terms[2].projected[j]+3*p-terms[3].projected[j]-terms[4].projected[j]-terms[5].projected[j])%p);
   for(let j=0;j<dimension;j++)if(row[j]){
    if(!basis[j]){const inverse=F.inv[row[j]];for(let k=j;k<dimension;k++)row[k]=row[k]*inverse%p;basis[j]=row;selected.push(terms);break;}
    const coefficient=row[j],previous=basis[j];for(let k=j;k<dimension;k++)row[k]=(row[k]+p*p-coefficient*previous[k])%p;
   }
   if(selected.length===dimension)return {empty:true,prime:p};
  }
 }
 const rows=selected.map(terms=>Array.from({length:cache.monomials},(_,j)=>terms[0].raw[j]+terms[1].raw[j]+terms[2].raw[j]-terms[3].raw[j]-terms[4].raw[j]-terms[5].raw[j]));
 return {rows:rows.map(row=>applyProjection(row,F.exact)).filter(row=>row.some(Boolean)),prime:p};
}

module.exports={independentRows,independentObserverRows,cachedObserverRows};
