"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {extended,seed}=require("../replay-rank-five-2p50.cjs");
function rows18(){const rows=[];for(let lo=0;lo<seed.kept.length;lo+=12){const z=extended.boundedExtension(seed.kept.slice(lo,lo+12),19,2**50-1);rows.push(...z.survivors.filter(r=>r.length===18));}return rows;}
function geometry(rows,known,hash){
 const sources=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],group=new Set([1]);
 for(const b of [13313n,39937n,...sources]){const u=Number(b%6656n);for(const a of [...group]){let x=a;do{group.add(x);x=x*u%6656;}while(x!==a);}}
 const N=1n<<64n,M=N*4n,mask=N-1n,words=new Set(),low32=new Set(),wordOrbits=[];
 for(const [j,b] of sources.entries()){let x=b%M,seen=new Set(),orbit=[];while(!seen.has(x)){seen.add(x);orbit.push(String(x));if(orbit.length-1>=[3,9][j])words.add(String((N-(x+3n)/4n)&mask));x=x*x%M;}if(x!==1n)throw Error("unexpected terminal");wordOrbits.push(orbit.length);}
 for(const w of words)low32.add(Number(BigInt(w)&0xffffffffn));
 const disc=new Set(),products=new Set(),used=new Set(),pool=new Set(known),unknown=new Set(),collision=[],allRoots=[],maxRows=[];
 let tries=0,matchedLow=0,above=0,maxBroad=0,maxDyadic=0,attainingBroad=-1,attainingDyadic=-1;
 for(const [i,row] of rows.entries()){
   const all=[3,5,7,19,31,223,607,...row].map(BigInt);
   let v=0,P=1n,open=[31n,223n,607n];
   for(const q of all){P*=q;let x=q+1n;while(x%2n===0n){v++;x/=2n;}}
   const broad=v+P.toString(2).length+5+9-1+22+26+427+475+1508;
   if(broad>=3329)above++;
   if(broad>maxBroad){maxBroad=broad;attainingBroad=i;}
   const dyadic=v+5+9+2*63+438+490+1508;
   if(dyadic>maxDyadic){maxDyadic=dyadic;attainingDyadic=i;}
   for(const n of row){const q=BigInt(n);open=[...open.filter(p=>(q+1n)%p!==0n),q];used.add(String(q));if(!pool.has(String(q)))unknown.add(String(q));}
   for(const q of open)if(q%4n===3n)disc.add(String(q));
   const ds=[1n];for(const q of open)if(q%4n===1n)ds.push(...ds.map(n=>n*q));
   const allow=ds.filter(q=>[...group].some(a=>a*Number(q%6656n)%6656===1)).map(String);allow.forEach(q=>products.add(q));allRoots.push(allow.join(","));
   const residues=new Uint32Array(1<<open.length);residues[0]=1;
   for(let j=0;j<open.length;j++){const L=1<<j,u=Number(open[j]&0xffffffffn);for(let k=0;k<L;k++)residues[L+k]=Math.imul(residues[k],u)>>>0;}
   for(let k=0;k<residues.length;k++){tries++;if(!low32.has(residues[k]))continue;matchedLow++;let product=1n;for(let j=0;j<open.length;j++)if((k>>j)&1)product=product*open[j]&mask;if(Number(product&0xffffffffn)!==residues[k])throw Error("low word mismatch");if(words.has(String(product)))collision.push([i,k,String(product)]);}
 }
 const sorted=s=>[...s].sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
 return {rows:rows.length,rowsHash:hash(rows.map(r=>r.join(",")).join("\n")+"\n"),group:[...group],pool:known.length,
   unusedByCertifiedPool:sorted(unknown),namedEntries:used.size,discriminants:sorted(disc),tipProducts:sorted(products),
   rowTipHash:hash(allRoots.join("\n")+"\n"),wordOrbits,wordCount:words.size,subsetTests:tries,lowWordMatches:matchedLow,
   wordCollisions:collision,broadCap:maxBroad,attainingBroad,broadAtLeast3329:above,conditionalDyadicCap:maxDyadic,attainingDyadic};
}
module.exports={rows18,geometry};
if(require.main===module){const a=geometry(rows18(),read("../rank-five-19-regular/complete.json").pool,s=>crypto.createHash("sha256").update(s).digest("hex"));require("node:assert/strict").deepEqual(a,read("geometry.json"));console.log(a.rows,a.subsetTests,a.wordCollisions.length,a.conditionalDyadicCap);}
