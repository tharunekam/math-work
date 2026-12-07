'use strict';
function auditRunBase(n,d){
const q=n+2;
function product(lo,hi){if(lo>hi)return 1n;if(hi-lo<32){let p=1n;for(let i=lo;i<=hi;i++)p*=BigInt(i);return p;}const m=Math.floor((lo+hi)/2);return product(lo,m)*product(m+1,hi);}
function brackets(lo,hi){let loM=1n,hiM=1n,exp=0;for(let i=lo;i<=hi;i++){loM*=BigInt(i);hiM*=BigInt(i);const k=hiM.toString(2).length-120;if(k>0){const scale=1n<<BigInt(k);loM/=scale;hiM=(hiM+scale-1n)/scale;exp+=k;}}
return {loM,hiM,exp};}
const cases=[[q-d+1,q,8n*BigInt(d+1),q-d-1,n+2*d],[q+1,q+d,BigInt(d+1),q-1,n+3*d+3]];
return cases.map(([a,b,m,c,e])=>{const p=product(a,b),lhs=m*p,rhs=BigInt(c)<<BigInt(e),br=brackets(a,b),upper=m*br.hiM<<BigInt(br.exp),lower=m*br.loM<<BigInt(br.exp);
 if(lower>lhs||upper<lhs)throw Error('mantissa bound');
 return {n,d,range:[a,b],terms:b-a+1,lhsBits:lhs.toString(2).length,rhsBits:rhs.toString(2).length,provesBound:lhs<=rhs,independentProvesBound:upper<=rhs,marginBits:(rhs/lhs).toString(2).length-1,lowerMantissa:String(br.loM),upperMantissa:String(br.hiM),shift:br.exp};});}
function odd(x){while((x&1n)===0n)x>>=1n;return x;}
function moment(d,xs) {
 const es=[1n];for(const e of xs){const z=1n<<BigInt(e);es.push(0n);for(let i=es.length-1;i>0;i--)es[i]+=z*es[i-1];}
 let out=1n,fac=1n;for(let j=1;j<es.length;j++){fac*=BigInt(d+j-1);out+=fac*es[j];}return out;
}
function literalMoment(d,xs) {
 let total=0n;
 for(let pick=0;pick<2**xs.length;pick++){
  let weight=1n,k=0;
  for(let i=0;i<xs.length;i++)if(Math.floor(pick/2**i)%2){weight*=BigInt(d+k)*(1n<<BigInt(xs[i]));k++;}
  total+=weight;
 }
 return total;
}
function band(n) {
 const z=n+2,M=1n<<BigInt(n),out=[];
 for(const sign of [-1,1]){let product=1n,lastOld=0,lastSimple=0,lastShared=0;
  for(let d=1;d<(sign<0?z:Math.max(100,z));d++){
   product*=odd(BigInt(sign<0?z-d+1:z+d));if(d%2)continue;
   const c=z+sign*d,p=Math.min(c,z),q=Math.max(c,z),A=BigInt(p)*M,B=BigInt(q)*M;
   const old=product<M,simple=2n*product<=A-2n;
   const shared=product*(2n*B-A+2n)<=(A-2n)*(B+1n);
   if(old)lastOld=d;if(simple)lastSimple=d;if(shared)lastShared=d;
   if(!old&&!simple&&!shared&&d>2)break;
  }
  out.push({old:z+sign*lastOld,simple:z+sign*lastSimple,shared:z+sign*lastShared});
 }
 return {n,old:[out[0].old,out[1].old],simple:[out[0].simple,out[1].simple],sharedMinimum:[out[0].shared,out[1].shared]};
}
function audit(){
 let corrections=0,pairs=0,eligible=0,forbidden=0;
 const ordinary=[],exceptional=[],facts=[1n];for(let j=1;j<=16;j++)facts.push(facts[j-1]*BigInt(j));
 for(let mask=1;mask<2**10;mask++){
  const xs=[];for(let e=1;e<=10;e++)if(Math.floor(mask/2**(e-1))%2)xs.push(e);
  if(xs.length%2===0)continue;
  const m=1n<<BigInt(xs[0]),product=1n<<BigInt(xs.reduce((a,b)=>a+b,0));
  for(const d of [1,3]){
   const h=xs.length+d-1,N=moment(d,xs),den=facts[h]/facts[d-1]*product,A=BigInt(h)*m;
   if(literalMoment(d,xs)!==N)throw Error('independent subset moment');
   if(A*N<(A+1n)*den)throw Error('mandatory minimum');
   if(A>2n&&(A-2n)*N>=A*den)throw Error('upper correction');
   const row={R:xs[0],m,h,N,den,count:xs.length};
   (d===1?ordinary:exceptional).push(row);corrections++;
  }
 }
 for(const s of ordinary)for(const t of exceptional){
  if(s.R!==t.R||s.h===t.h||t.count<3)continue;
  const p=Math.min(s.h,t.h),q=Math.max(s.h,t.h),A=BigInt(p)*s.m,B=BigInt(q)*s.m;
  if(A<=2n)continue;pairs++;
  const U=odd(facts[q]/facts[p]);
  const x=s.N*t.den,y=t.N*s.den,hi=x>y?x:y,lo=x>y?y:x;
  if(hi*(A-2n)*(B+1n)>=lo*A*B)throw Error('joint ratio');
  if(U*(2n*B-A+2n)<=(A-2n)*(B+1n)){eligible++;if(s.N===t.N)throw Error('collision');forbidden++;}
 }
 const boxes=[5,7,9,17,51,101,1001,2003,10001].map(band);
 const bases=auditRunBase(10000003,471276);
 if(!bases.every(r=>r.provesBound&&r.independentProvesBound))throw Error('run bound');
 return {normalizations:corrections,pairs,eligible,forbidden,examples:boxes,runBase:bases};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(audit(),null,2));
