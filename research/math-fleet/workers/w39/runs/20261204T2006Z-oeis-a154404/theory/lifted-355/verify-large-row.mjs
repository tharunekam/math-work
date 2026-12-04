function profile(s,oldText,cert,ext) {
 const old=JSON.parse(oldText.replace(/:\s*(\d+)(?=\s*[,}])/g,':"$1"'));
 const pairs=[...Object.entries(old),...cert.groups.flatMap(g=>g.assignments.map(v=>[v.p,v.residue])),...ext.additions.map(v=>[v.p,v.r])].map(([p,r])=>[BigInt(p),BigInt(r)]);
 function fib(k,p){if(k===0n)return [0n,1n];const [f,g]=fib(k/2n,p),u=f*(2n*g-f+p)%p,v=(g*g+f*f)%p;return k%2n?[v,(u+v)%p]:[u,v];}
 return pairs.map(([p,r])=>{const f=fib(BigInt(s),p)[0];return {p:String(p),f:String(f),r:String(r),c:String((r-f+p)%p)};});
}

function modularCatalan(t,profile) {
 const M=profile.reduce((a,q)=>a*BigInt(q.p),1n),N=2*t,root=Math.floor(Math.sqrt(N)),base=[];
 const small=new Uint8Array(root+1);for(let p=2;p<=root;p++){if(small[p])continue;base.push(p);for(let j=p*p;j<=root;j+=p)small[j]=1;}
 const S=262144;let accumulator=1n,block=1n,blockSize=0,nPrime=0,nonzeroExponents=0;
 function incorporate(p){nPrime++;let e=0;for(let z=p;z<=N;z*=p){e+=Math.floor(N/z)-2*Math.floor(t/z);if((t+1)%z===0)e--;if(z>Math.floor(N/p))break;}if(e<0)throw Error("valuation");if(e===0)return;nonzeroExponents++;block*=e===1?BigInt(p):BigInt(p)**BigInt(e);if(++blockSize===80){accumulator=(accumulator*block)%M;blockSize=0;block=1n;}}
 incorporate(2);
 for(let low=3;low<=N;low+=2*S){const high=Math.min(N,low+2*S-2),length=1+Math.floor((high-low)/2),a=new Uint8Array(length);
   for(const p of base){if(p===2)continue;if(p*p>high)break;let first=Math.max(p*p,Math.ceil(low/p)*p);if(first%2===0)first+=p;for(let j=(first-low)/2;j<length;j+=p)a[j]=1;}
   for(let i=0;i<length;i++)if(!a[i])incorporate(low+2*i);
 }
 const value=accumulator*block%M,good=[],rows=profile.map(q=>{const p=BigInt(q.p),v=value%p,target=BigInt(q.c),residual=(target-v+p)%p;if(residual===0n)good.push(q.p);return {...q,catalan:String(v),residual:String(residual)};});
 return {t,primeEnumerationLimit:N,primeCount:nPrime,positiveExponentCount:nonzeroExponents,combinedModulusBits:M.toString(2).length,catalanCombinedResidue:String(value),screeningPrimes:good,rows};
}

function corroborateLarge(t,profile) {
 const top=2*t+1,half=Math.floor(top/2),bits=new Uint8Array((half>>>3)+1);
 function isSet(j){return (bits[j>>>3]>>>(j&7))&1;}
 for(let p=3;p*p<=top;p+=2)if(!isSet(p>>>1))for(let j=(p*p)>>>1;j<=half;j+=p)bits[j>>>3]|=1<<(j&7);
 const M=profile.reduce((a,x)=>a*BigInt(x.p),1n);let acc=1n,packet=1n,ct=0,nPrime=0,parity=null;
 function take(p){nPrime++;let u=t,v=t+1,carry=0,k=0;while(u||v||carry){carry=Number((u%p)+(v%p)+carry>=p);k+=carry;u=Math.floor(u/p);v=Math.floor(v/p);}let d=top;while(d%p===0){k--;d/=p;}if(k<0)throw Error("negative");if(p===2)parity=k;if(k){packet*=BigInt(p)**BigInt(k);if(++ct===121){acc=acc*packet%M;ct=0;packet=1n;}}}
 take(2);for(let p=3;p<=top;p+=2)if(!isSet(p>>>1))take(p);
 const z=acc*packet%M;
 return {t,method:"Full odd Eratosthenes bitset; Kummer carries in binom(2t+1,t) minus the prime valuation of 2t+1, then exact modular product.",numberOfPrimesThrough2tPlus1:nPrime,catalanEven:parity>0,valuationAt2:parity,catalanCombinedResidue:String(z),allNonzero:profile.every(q=>z%BigInt(q.p)!==BigInt(q.c))};
}

function extendObstruction(profile,s,t,r1,r2){
 const need=(ok,m)=>{if(!ok)throw Error(m);},gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x<0n?-x:x;};
 const P=profile.reduce((a,x)=>a*BigInt(x.p),1n),mod=2n*P,crt=(a,m,b,n)=>{let r0=m,r1=n,u0=1n,u1=0n;while(r1){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[u0,u1]=[u1,u0-q*u1];}need(r0===1n,"coprime CRT");return a+m*((((b-a)*u0)%n+n)%n);};
 let r=1n,current=2n;for(const q of profile){r=crt(r,current,BigInt(q.r),BigInt(q.p));current*=BigInt(q.p);}
 const mult=(a,b)=>[(a[0]*b[0]+a[1]*b[2])%mod,(a[0]*b[1]+a[1]*b[3])%mod,(a[2]*b[0]+a[3]*b[2])%mod,(a[2]*b[1]+a[3]*b[3])%mod];
 let exp=BigInt(s),matrix=[1n,1n,1n,0n],result=[1n,0n,0n,1n];while(exp){if(exp%2n)result=mult(result,matrix);matrix=mult(matrix,matrix);exp/=2n;}
 const F=result[1];need(F%2n===0n&&profile.every(z=>F%BigInt(z.p)===BigInt(z.f)),"Fibonacci profile");
 need(r1.catalanCombinedResidue===r2.catalanCombinedResidue&&r2.catalanEven&&!r1.screeningPrimes.length,"independent Catalan mismatch");
 const rem=BigInt(r1.catalanCombinedResidue),C=rem%2n?rem+P:rem,delta=(r-F-C+2n*mod)%mod;
 need(gcd(delta,mod)===1n&&r1.rows.every(q=>delta%BigInt(q.p)===BigInt(q.residual)),"full residual CRT");
 const zeros=profile.filter(q=>q.c==="0").map(q=>q.p),nonzero=profile.filter(q=>q.c!=="0");
 const rowMod=2n*nonzero.reduce((a,v)=>a*BigInt(v.p)*BigInt(v.p),1n);
 return {wheelPrimes:profile.length,s:String(s),t,combinedIndexPeriod:"2248776129600",zeroTargets:zeros,numberNonzeroTargets:nonzero.length,shiftParity:"even",catalanValuationAt2:r2.valuationAt2,modulusBits:P.toString(2).length,zeroScreeningPrimes:r1.screeningPrimes,cat5_19_211:r1.rows.filter(z=>zeros.includes(z.p)),allPrimeRows:r1.rows,segmentedSievePrimeCount:r1.primeCount,fullSievePrimeCount:r2.numberOfPrimesThrough2tPlus1,positiveValuationsFirstMethod:r1.positiveExponentCount,combinedOddModulus:String(P),wholeWheelResidueMod2P:String(r),FibonacciResidueMod2P:String(F),catalanResidueMod2P:String(C),primeResidualClassMod2P:String(delta),gcdPrimeResidualClassWith2P:"1",rowCongruenceForcingAll352NonzeroProfiles:"t congruent to -2 modulo 2 times the squares of the 352 primes with nonzero target",rowCongruenceModulusBits:rowMod.toString(2).length,rootProved:false};
}


const {readFileSync} = await import("node:fs");
const {createHash} = await import("node:crypto");
const {resolve} = await import("node:path");
const {fileURLToPath} = await import("node:url");
const base=process.argv[2]||fileURLToPath(new URL(".",import.meta.url));
const read=(path,sha)=>{const b=readFileSync(resolve(base,path));const id=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");if(id!==sha)throw Error("input SHA mismatch: "+path);return b.toString("utf8");};
const old=read("../weighted-joint-55.json","65401e738f337f30de5c25754a6de592b58792ff");
const a=JSON.parse(read("../lifted-347/certificate.json","571ead80b8f4f45b6c83284f5f011569625cfc3b"));
const b=JSON.parse(read("certificate.json","f6079fda81db6ed79fffed22b7743844f678cea0"));
const s="948643375683",t=107440632;
const data=profile(s,old,a,b),first=modularCatalan(t,data),second=corroborateLarge(t,data);
console.log(JSON.stringify(extendObstruction(data,s,t,first,second),null,2));
