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
function auditPrefix(n,order,extensions,report){
 const items=residueClasses(order,extensions).filter(z=>report.moduli.includes(String(z.m)));
 if(items.length!==report.moduli.length)throw Error("wrong moduli");
 const limit=BigInt(report.first_unchecked),parts=[[],[]],cost=[1,1];
 for(const z of items.slice().sort((a,b)=> a.m<b.m?-1:1)){const t=cost[0]<=cost[1]?0:1;parts[t].push(z);cost[t]*=z.values.length;}
 function expand(sub){let modulus=1n,roots=[0n];for(const row of sub){
  const next=[],inv=invert(modulus,row.m);
  for(const v of row.values)for(const a of roots)next.push(a+modulus*positiveMod((v-a)*inv,row.m));
  modulus*=row.m;roots=next;
 }return {modulus,roots};}
 const A=expand(parts[0]),B=expand(parts[1]),P=A.modulus,Q=B.modulus,inv=invert(P,Q);
 if(P*Q!==BigInt(report.combined_modulus))throw Error("split modulus");
 const ys=B.roots.map(b=>b*inv%Q).sort((a,b)=>a<b?-1:a>b?1:0);
 function lower(x){let a=0,b=ys.length;while(a<b){const j=(a+b)>>1;if(ys[j]<x)a=j+1;else b=j;}return a;}
 let count=0,min=null,max=0n,product=1n,chunk=1n;
 for(const a of A.roots){
  if(a>=limit)continue;
  const offset=a*inv%Q,span=(limit-a-1n)/P;
  function visit(lo,hi){const end=lower(hi+1n);for(let j=lower(lo);j<end;j++){
   const v=a+P*positiveMod(ys[j]-offset,Q);
   if(v>=limit||v<1n)throw Error("range");if(v===1n)continue;
   count++;if(min===null||v<min)min=v;if(v>max)max=v;chunk*=v;
   if(count%8===0){product=product*chunk%n;chunk=1n;}
  }}
  if(span>=Q-1n)visit(0n,Q-1n);
  else if(offset+span<Q)visit(offset,offset+span);
  else{visit(offset,Q-1n);visit(0n,offset+span-Q);}
 }
 product=product*chunk%n;
 let aa=n,bb=product;while(bb)[aa,bb]=[bb,aa%bb];
 if(aa!==1n)throw Error("nontrivial batch gcd "+aa);
 if(count!==report.representatives_checked||String(min)!==report.smallest_nontrivial||String(max)!==report.last_checked)throw Error("independent unsorted prefix");
 for(const item of items)if(!item.values.includes(limit%item.m))throw Error("cutoff not admissible");
 return {checked:count,minimum:String(min),maximum:String(max),residue_product:String(product),gcd:String(aa),left_count:A.roots.length,right_count:B.roots.length};
}
module.exports={residueClasses,explicitCensus,meetInMiddle,auditPrefix};
