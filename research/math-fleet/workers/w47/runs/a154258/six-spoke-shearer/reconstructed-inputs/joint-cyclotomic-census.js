"use strict";
function intPowMod(a,d,q){let r=1;while(d){if(d%2)r=r*a%q;a=a*a%q;d=Math.floor(d/2);}return r;}
function positiveMod(a,n){a%=n;return a<0n?a+n:a;}
function invert(a,n){let r=n,s=positiveMod(a,n),u=0n,v=1n;while(s){const q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v];}if(r!==1n)throw Error("non-coprime CRT");return positiveMod(u,n);}
function residueClasses(order,extensions) {
 const ret=[{m:BigInt(order.modulus),values:order.residues.map(BigInt)}],seen=new Set();
 for(const row of extensions)for(const z of row.elements){
  if(seen.has(z.q))throw Error("duplicate modulus");seen.add(z.q);
  const vals=[];for(let a=1;a<z.q;a++)if(intPowMod(a,row.degree,z.q)===1)vals.push(BigInt(a));
  if(vals.length!==row.degree)throw Error("root count");
  ret.push({m:BigInt(z.q),values:vals});
 }
 return ret;
}
function explicitCensus(n,order,extensions){
 const cls=residueClasses(order,extensions);let rows=[0n],M=1n;
 for(const {m,values} of cls){
  const inv=invert(M,m),next=[];
  for(const x of rows){const rem=x%m;for(const a of values)next.push(x+M*positiveMod((a-rem)*inv,m));}
  M*=m;rows=next;
 }
 const hits=[];let min=M+1n,tries=0;
 for(const p of rows){if(p===1n)continue;if(p<min)min=p;if(n%p===0n)hits.push(String(p));tries++;}
 if(hits.length)throw Error("divisor found "+hits.join(","));
 const T=M+1n;let k=0,z=n;while(z>=T){k++;z/=T;}
 return {degrees:extensions.map(x=>x.degree),auxiliary_primes:extensions.flatMap(x=>x.elements.map(e=>e.q)),
   modulus:String(M),classes:rows.length,nontrivial_representatives_checked:tries,smallest_nontrivial_residue:String(min),
   first_unchecked:String(T),cofactor_cap:k,primitive_cap:k+1,hits};
}
function meetInMiddle(n,order,extensions,maxChecked,keepPrimes){
 const rows=residueClasses(order,extensions).filter(z=>!keepPrimes||z.m===BigInt(order.modulus)||keepPrimes.includes(Number(z.m)));
 const M=rows.reduce((a,z)=>a*z.m,1n);
 const sets=rows.map(({m,values})=>{const v=M/m,coef=v*invert(v,m);return values.map(x=>coef*x%M);}).sort((a,b)=>b.length-a.length);
 const side=[[],[]],sizes=[1,1];for(const z of sets){const s=sizes[0]<sizes[1]?0:1;side[s].push(z);sizes[s]*=z.length;}
 function half(parts){let a=[0n];for(const sub of parts){const b=[];for(const x of a)for(const y of sub){const v=x+y;b.push(v>=M?v-M:v);}a=b;}return a;}
 const left=half(side[0]),right=half(side[1]).sort((a,b)=>a<b?-1:a>b?1:0);
 function firstAtLeast(x){let lo=0,hi=right.length;while(lo<hi){const m=Math.floor((lo+hi)/2);if(right[m]<x)lo=m+1;else hi=m;}return lo;}
 const heap=[];function earlier(a,b){return a.value<b.value;}
 function push(x){let i=heap.length;heap.push(x);while(i){const p=(i-1)>>1;if(!earlier(x,heap[p]))break;heap[i]=heap[p];i=p;}heap[i]=x;}
 function pop(){const a=heap[0],x=heap.pop();if(heap.length){let i=0;while(2*i+1<heap.length){let c=2*i+1;if(c+1<heap.length&&earlier(heap[c+1],heap[c]))c++;if(!earlier(heap[c],x))break;heap[i]=heap[c];i=c;}heap[i]=x;}return a;}
 for(const a of left){let j=firstAtLeast(M-a);if(j===right.length)j=0;const v=(a+right[j])%M;push({a,j,used:0,value:v});}
 let checked=0,last=0n,first=null;
 while(heap.length&&checked<maxChecked){
  const z=pop(),v=z.value;if(v<=last)throw Error("non-increasing or duplicated CRT residue");last=v;
  if(v!==1n){if(first===null)first=v;if(n%v===0n)throw Error("actual divisor "+v);checked++;}
  if(++z.used<right.length){z.j=(z.j+1)%right.length;z.value=(z.a+right[z.j])%M;push(z);}
 }
 const T=heap.length?heap[0].value:M+1n;let k=0,t=n;while(t>=T){k++;t/=T;}
 return {moduli:rows.map(z=>String(z.m)),residue_counts:rows.map(z=>z.values.length),combined_modulus:String(M),total_classes:String(rows.reduce((a,z)=>a*BigInt(z.values.length),1n)),
   left_count:left.length,right_count:right.length,representatives_checked:checked,smallest_nontrivial:String(first),last_checked:String(last),first_unchecked:String(T),cofactor_cap:k,primitive_cap:k+1};
}
function jointResidueCensus(n,order,diagonals,exhaust=true){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function modPow(a,i,m){let z=1n;for(;i;i>>=1n){if(i&1n)z=z*a%m;a=a*a%m;}return z;}
 let M=BigInt(order.modulus),period=2,cosets=[1n];
 if(n%M!==BigInt(order.residues[1])||(n%M)**2n%M!==1n)throw Error("base orbit");
 const history=[];
 for(const row of diagonals){
  const m=BigInt(row.modulus),g=gcd(M,m),z=n%m;
  const d=row.exponents.findIndex((v,i)=>i&&v==="1");const degree=d<0?row.degree:d;
  if(modPow(z,BigInt(degree),m)!==1n||Array.from({length:degree-1},(_,i)=>i+1).some(e=>modPow(z,BigInt(e),m)===1n))throw Error("relative period length");
  const overlap=Number(gcd(BigInt(period),BigInt(degree))),reps=[];
  for(const c of cosets){for(let j=0;j<overlap;j++){const s=modPow(z,BigInt(j),m),delta=s-c;if(delta%g)continue;
    const q=m/g,x=q===1n?0n:positiveMod(delta/g*invert(M/g,q),q);
    reps.push(c+M*x);
  }}
  period=period/overlap*degree;M=M/g*m;cosets=reps;
  if(!Number.isSafeInteger(period)||!cosets.length)throw Error("bad cyclic index");
  history.push({degree:row.degree,period,cosets:cosets.length,modulus:String(M)});
 }
 let lowest=M+1n,checked=0,prod=1n,chunk=1n;
 if(exhaust){const step=n%M;for(const c of cosets){let x=c;for(let i=0;i<period;i++){
   if(x!==1n){if(x<lowest)lowest=x;if(n%x===0n)throw Error("true divisor "+x);
    checked++;chunk*=x;if(checked%8===0){prod=prod*chunk%n;chunk=1n;}}x=x*step%M;
  }if(x!==c)throw Error("orbit did not close");}
 prod=prod*chunk%n;if(gcd(n,prod)!==1n)throw Error("nontrivial class product gcd");}
 let cap=0;for(let z=n;z>=M+1n;z/=M+1n)cap++;
 return {degrees:diagonals.map(z=>z.degree),history,coset_representatives:cosets.map(String),period,modulus:String(M),classes:String(BigInt(period)*BigInt(cosets.length)),checked,smallest:exhaust?String(lowest):null,product:exhaust?String(prod):null,primitive_cap:exhaust?cap+1:null};
}
module.exports={jointResidueCensus};
