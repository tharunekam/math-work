"use strict";
function rootFilter(C,maxE=60,primes=[5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]) {
 if(maxE<2||maxE>63)throw Error("the exponent must fit the odd-power mask");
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


function checkRootProduct(tip,C,filter,floorRoot,r0=(1n<<48n),limit=null){const t=BigInt(tip),cap=(C/r0+1n)/2n,F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;let Hcount=0,direct=0,possibleRoots=0,masked=0,exact=0,congruent=0;const hits=[];for(let u=t;u<=cap;u*=P)for(let v=u;v<=cap;v*=F){if(v%6656n!==1n)continue;for(let w=v;w<=cap;w*=39937n)for(let H=w;H<=cap;H*=13313n){if(limit!==null&&Hcount>=limit)return {tip:String(t),Hcount,direct,possibleRoots,masked,exact,congruent,hits};Hcount++;const hmod=H%3n;if(hmod===1n&&H>1n){direct++;const s=2n*H-1n;if(C%s===0n)hits.push({case:"direct",s:String(s),H:String(H)})}const val=C/(2n*H),max=Math.floor((val.toString(2).length-1)/48),res=filter.remainders(H);for(let e=hmod===1n?3:2;e<=max;e+=2){possibleRoots++;const m=filter.allowed(e,res);if(m===0){masked++;continue}const r=floorRoot(val,e)+1n;exact++;if(r%39936n!==13313n||r<=r0)continue;congruent++;if(C%r===0n)hits.push({case:"root",r:String(r),H:String(H),e,possibleOddPowers:m})}}}return {tip:String(t),Hcount,direct,possibleRoots,masked,exact,congruent,hits}}


module.exports={rootFilter,exactFloorRoot,checkRootProduct};
if(require.main===module){const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),f=rootFilter(C,63);console.log(JSON.stringify(checkRootProduct(process.argv[2],C,f,exactFloorRoot)));}
