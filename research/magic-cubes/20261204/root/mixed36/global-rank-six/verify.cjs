'use strict';
const k=4222483867;
function factor(n){const a=[];for(let i=2;i*i<=n;i++)while(n%i===0){a.push(i);n/=i;}if(n>1)a.push(n);return a;}
function mod(n,m){return (n%m+m)%m;}
function discreteTable(q){
 const phi=q===9?6:q-1;
 for(let g=2;g<q;g++){const log=new Map();let x=1;for(let i=0;i<phi;i++){if(log.has(x))break;log.set(x,i);x=x*g%q;}
  if(log.size===phi&&x===1)return {g,log};}throw Error('no primitive generator');
}
function det3(m){const [[a,b,c],[d,e,f],[g,h,i]]=m;return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);}
function run(){
 const p=factor(k);if(new Set(p).size!==6||p.some(x=>x%3!==1)||k%9!==1)throw Error('unexpected factorization');
 const full=[],generators=[],matrix=[];
 for(const q of [...p,9]){const {g,log}=discreteTable(q);generators.push(g);const v=p.map(a=>a===q?null:log.get(a%q));full.push(v);
  const row=v.map(a=>a===null?null:a%3);if(q!==9)row[p.indexOf(q)]=mod(-row.reduce((a,b)=>a+(b||0),0),3);
  matrix.push(row);}
 const kernel=[];for(let n=0;n<3**6;n++){const v=[];let h=n;for(let k=0;k<6;k++){v.push(h%3);h=Math.floor(h/3);}
  if(matrix.every(r=>r.reduce((s,x,k)=>s+x*v[k],0)%3===0))kernel.push(v);}
 const candidates=kernel.filter(v=>v.some(x=>x!==0)).sort((u,v)=>u.filter(x=>x).length-v.filter(x=>x).length ||u.join('').localeCompare(v.join('')));
 const ks=[],span=new Map([['000000',Array(6).fill(0)]]);for(const v of candidates){if(span.has(v.join('')))continue;ks.push(v);const prev=[...span.values()];for(const w of prev)for(const s of [1,2]){const z=w.map((a,i)=>(a+s*v[i])%3);span.set(z.join(''),z);}}
 let minor;outer:for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++)for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let h=j+1;h<6;h++){const rowIds=[a,b,c], colIds=[i,j,h],m=rowIds.map(r=>colIds.map(k=>matrix[r][k])),d=det3(m);
  if(d%3){minor={row_labels:rowIds.map(t=>[...p,9][t]),column_labels:colIds.map(t=>p[t]),m,integer_determinant:d,F3_determinant:mod(d,3)};break outer;}}
 if(!minor||ks.length!==3||kernel.length!==27||span.size!==27)throw Error('rank certificate failure');
 return {N:216*k,parameter:k,factors:p,row_labels:[...p,9],primitive_generators:generators,full_discrete_logs:full,matrix,minor,right_kernel_basis:ks,right_kernel_size:kernel.length,matrix_rank:3,upper_bound:7+6-2*3-1};
}

function bitSqrt(n){
 if(n<0n)throw Error('negative integer');
 let rem=n,res=0n,c=1n;while((c<<2n)<=n)c<<=2n;
 while(c>0n){if(rem>=res+c){rem-=res+c;res=(res>>1n)+c;}else res>>=1n;c>>=2n;}
 return res;
}
function parity(){
 const N=216n*BigInt(k),U0=[342,5208,618,11742,12696,15000],tests=[[17,11],[29,19],[37,11],[37,27],[41,6],[53,48]];
 if(721n*35929n*35208n!==N ||54n*16889935468n!==N)throw Error('scale mismatch');
 const points=U0.map(m=>{const M=BigInt(m),W=bitSqrt(3n*M*(4n*N-M**3n));
  if(W**2n!==3n*M*(4n*N-M**3n))throw Error('input point');
  const X=12n*N,Y=X*W;
  if(Y**2n!==X**3n*M-432n*N**2n*M**4n)throw Error('point off curve');
  return {M:m,mu:m/6,U_fraction:[String(X),String(M)],V_fraction:[String(Y),String(M*M)]};});
 const rows=tests.map(([p,e])=>{
  const q=BigInt(p);if(factor(p).length!==1||6n*N%q===0n||(BigInt(e)**3n-432n*N**2n)%q!==0n)throw Error('bad place');
  const squares=new Set(Array.from({length:p},(_,a)=>a*a%p));
  return U0.map(m=>{const n=Number(12n*N%q),d=m%p;
   // (U-e) differs from d*(n-e*d) by the square d^2.
   const w=mod(d*(n-e*d),p);
   if(!w)throw Error('not a unit');return squares.has(w)?0:1;
  });});
 const signatures=U0.map((_,i)=>rows.reduce((acc,r,j)=>acc+(r[i]<<j),0));
 const parityMasks=Array.from({length:64},(_,n)=>signatures.reduce((a,b,i)=>a^((n>>i&1)?b:0),0));
 if(new Set(parityMasks).size!==64)throw Error('signatures are dependent');
 return {M:U0,points,tests,quadratic_character_rows:rows,signature_columns:signatures,
    distinct_combined_signatures:new Set(parityMasks).size,index_of_2E:64,parity_masks_indexed_by_source_subset:parityMasks};
}
console.log(JSON.stringify({descent:run(),parity:parity()},null,2));
