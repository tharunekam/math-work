"use strict";
function statistics(rows,parts,oldPool){
 const mod=1n<<66n,M=1n<<64n,mask=M-1n,table=new Uint8Array(65536),lo=new Set(),words=new Set(),catalogue=new Set(oldPool),discs=new Set(),products=new Set(),group=new Set([1]),orbit=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,10321n];
 for(const [i,b]of orbit.entries()){let x=b%mod;const seen=new Set();for(let j=0;!seen.has(x);j++){seen.add(x);if(j>=[3,9,9][i]){const u=(M-(x+3n)/4n)&mask;words.add(u);const w=Number(u&0xffffffffn);table[w&65535]=1;lo.add(w)}x=x*x%mod;}if(x!==1n)throw Error("nonterminal orbit")}
 for(const b of [13313n,39937n,10321n,...orbit.slice(0,2)]){const t=Number(b%6656n);for(const x of [...group]){let z=x;do{group.add(z);z=z*t%6656}while(x!==z)}}if(group.size!==192)throw Error("wrong subgroup");
 const nu=q=>{let a=q+1n,i=0;while((a&1n)===0n){a>>=1n;i++}return i},array=new Uint32Array(1<<21);
 const summary={rows:0,subsets:0,pass16:0,pass32:0,wordCollisions:[],maxCap:0,attaining:null,tableWords:words.size};
 for(const part of parts)for(const input of part.records){if(!input.named.length)continue;const row=rows[input.i].map(BigInt);let tips=[31n,223n,607n];for(const q of row)tips=[...tips.filter(p=>(q+1n)%p!==0n),q];
 const fixedWeight=[3n,5n,7n,19n,31n,223n,607n,...row].reduce((v,q)=>v+nu(q),0);
 for(const ref of input.named){const q=BigInt(ref),ts=[...tips.filter(p=>(q+1n)%p!==0n),q],h=ts.length;catalogue.add(ref);summary.rows++;summary.subsets+=2**h;if(h>21)throw Error("unexpected tip count");const cap=fixedWeight+nu(q)+6+8+3*63+424+474+1507;if(cap>summary.maxCap){summary.maxCap=cap;summary.attaining={i:input.i,q:ref}}
 let sub=[1n];for(const t of ts){if(t%4n===3n)discs.add(String(t));else{const len=sub.length;for(let k=0;k<len;k++)sub.push(sub[k]*t)}}for(const y of sub)if(group.has(Number(y%6656n)))products.add(String(y));
 array[0]=1;for(let j=0;j<h;j++){const len=1<<j,x=Number(ts[j]&0xffffffffn);for(let k=0;k<len;k++){const idx=k+len,w=Math.imul(array[k],x)>>>0;array[idx]=w;if(!table[w&65535])continue;summary.pass16++;if(!lo.has(w))continue;summary.pass32++;let a=1n;for(let l=0;l<=j;l++)if((idx>>>l)&1)a=a*ts[l]&mask;if(Number(a&0xffffffffn)!==w)throw Error("mismatched low word");if(words.has(a))summary.wordCollisions.push({i:input.i,q:ref,idx,product:String(a)})}}
 }}
 const sort=(a,b)=>a.length-b.length||a.localeCompare(b);
 return {...summary,pool:[...catalogue].sort(sort),discriminants:[...discs].sort(sort),products:[...products].sort(sort)};
}
module.exports={statistics};
