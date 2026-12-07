"use strict";

function rootFilter(C,maxE=60,primes=[5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]) {
 if(maxE<2||maxE>62)throw Error("the exponent must fit the odd-power mask");
 const tables=[],groups=[];
 for(const p of primes){if(p<=2||Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,j)=>j+2).some(q=>p%q===0))throw Error("modulus is not an odd prime");
   const table=new Uint32Array((maxE+1)*p),cm=Number(C%BigInt(p)),inv=Array(p);
   inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-(Math.floor(p/i)*inv[p%i])%p;
   for(let x=1;x<p;x++){const powers=[1];for(let i=1;i<=maxE;i++)powers.push(powers[i-1]*x%p);for(let e=2;e<=maxE;e++){const scale=inv[2*powers[e]%p];for(let a=1;a<e;a+=2){const h=(cm+powers[a])*scale%p;table[e*p+h]|=1<<((a-1)/2)}}}
   tables.push({p,table});let group=groups.at(-1);if(!group||group.M>Math.floor((2**50)/p)){group={M:1,primes:[]};groups.push(group)}group.M*=p;group.primes.push(p);
 }
 function remainders(H){const residues=[];for(const g of groups){const value=Number(H%BigInt(g.M));for(const p of g.primes)residues.push(value%p)}return residues}
 function allowed(e,residues){let mask=(2**Math.floor(e/2)-1)>>>0;for(let i=0;i<tables.length&&mask;i++){const {p,table}=tables[i];mask&=table[e*p+residues[i]]}return mask>>>0}
 return {tables,groups,remainders,allowed}
}

function exactFloorRoot(n,e) {
 const k=BigInt(e),bits=n.toString(2).length,t=Math.max(bits-51,0);
 const log=(Math.log2(Number(n>>BigInt(t)))+t)/e,shift=Math.floor(log)-47;
 let x=BigInt(Math.ceil(2**(log-shift)*(1+1e-11)));
 if(shift>=0)x<<=BigInt(shift);else x>>=BigInt(-shift);
 if(x<1n)x=1n;
 while(x**k<n)x+=(x>>40n)+1n;
 while(true){const z=((k-1n)*x+n/(x**(k-1n)))/k;if(z>=x)break;x=z}
 if(x**k>n||(x+1n)**k<=n)throw Error("incorrect root bounds");
 return x
}


function checkRootProduct(tip,C,filter,floorRoot,r0=(1n<<51n),limit=null){const t=BigInt(tip),cap=(C/r0+1n)/2n,F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;let Hcount=0,direct=0,possibleRoots=0,masked=0,exact=0,congruent=0;const hits=[];for(let x=t;x<=cap;x*=10321n)for(let u=x;u<=cap;u*=P)for(let v=u;v<=cap;v*=F){if(v%6656n!==1n)continue;for(let w=v;w<=cap;w*=39937n)for(let H=w;H<=cap;H*=13313n){if(limit!==null&&Hcount>=limit)return {tip:String(t),Hcount,direct,possibleRoots,masked,exact,congruent,hits};Hcount++;const hmod=H%3n;if(hmod===1n&&H>1n){direct++;const s=2n*H-1n;if(C%s===0n)hits.push({case:"direct",s:String(s),H:String(H)})}const val=C/(2n*H),max=Math.floor((val.toString(2).length-1)/51),res=filter.remainders(H);for(let e=hmod===1n?3:2;e<=max;e+=2){possibleRoots++;const m=filter.allowed(e,res);if(m===0){masked++;continue}const r=floorRoot(val,e)+1n;exact++;if(r%39936n!==13313n||r<=r0)continue;congruent++;if(C%r===0n)hits.push({case:"root",r:String(r),H:String(H),e,possibleOddPowers:m})}}}return {tip:String(t),Hcount,direct,possibleRoots,masked,exact,congruent,hits}}

function selfTest() {
 const assert=require("node:assert/strict"),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),f=rootFilter(C);
 let explicit=0,positive=0;
 for(const {p,table}of f.tables){if(p>47)continue;const n=BigInt(p);for(let e=2;e<=12;e++)for(let a=1;a<e;a+=2){const legal=new Set();for(let x=1;x<p;x++){const y=BigInt(x),left=y**BigInt(e)%n,minus=y**BigInt(a)%n;for(let h=0;h<p;h++)if((2n*BigInt(h)*left-minus-C)%n===0n)legal.add(h)}for(let h=0;h<p;h++){assert.equal(Boolean(table[e*p+h]&(1<<((a-1)/2))),legal.has(h));explicit++}}}
 for(let i=0;i<36;i++){const u=BigInt([163,167,173,179,181,191][i%6]),H=BigInt(7*i*i+3),a=1+2*(i%4),b=1+i%7,e=a+b,n=u**BigInt(a)*(2n*H*u**BigInt(b)-1n),g=rootFilter(n,e,[5,7,11,17,19,23,29,31]);assert.ok(g.allowed(e,g.remainders(H))&(1<<((a-1)/2)));positive++}
 const filtered=checkRootProduct("1",C,f,exactFloorRoot,1n<<51n,10000),plain=checkRootProduct("1",C,{remainders:()=>[],allowed:()=>1},exactFloorRoot,1n<<51n,10000);
 assert.equal(filtered.possibleRoots,plain.exact);assert.deepEqual(filtered.hits,plain.hits);assert.equal(filtered.direct,plain.direct);assert.equal(filtered.masked+filtered.exact,plain.exact);
 return {explicit,positive,filtered,plain};
}
module.exports={rootFilter,exactFloorRoot,checkRootProduct,selfTest};
if(require.main===module){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 if(process.argv[2]==="test")console.log(JSON.stringify(selfTest(),null,2));
 else if(process.argv[2])console.log(JSON.stringify(checkRootProduct(process.argv[2],C,rootFilter(C),exactFloorRoot),null,2));
 else throw Error("pass test or the required decimal tip product");
}
