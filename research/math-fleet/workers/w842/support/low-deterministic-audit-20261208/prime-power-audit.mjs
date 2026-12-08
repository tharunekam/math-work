import {readFileSync} from "node:fs";
function solve(raw){
 const start=Date.now(),rows=raw.trim().split("\n").slice(1).map(s=>s.split(",").map(Number)),max=Math.max(...rows.map(r=>r[2]));
 const spf=new Uint32Array(max+1),prev=new Uint32Array(max+1),pp=new Uint32Array(max+1);
 for(let i=2;i<=max;i++){if(!spf[i])for(let j=i;j<=max;j+=i)if(!spf[j])spf[j]=i;prev[i]=spf[i]===i?i:prev[i-1];}
 for(let i=2;i<=max;i++)if(spf[i]===i)for(let q=i;q<=max;q*=i)pp[q]=i;
 const prevpp=new Uint32Array(max+1);for(let i=2;i<=max;i++)prevpp[i]=pp[i]?i:prevpp[i-1];
 function div(n){let ds=[1];while(n>1){const p=spf[n],k=ds.length;let pow=1;while(n%p===0){n/=p;pow*=p;for(let i=0;i<k;i++)ds.push(ds[i]*pow);}}return ds.sort((a,b)=>a-b);}
 let cachedM=0,ldiv={};
 function search(m,c,extended){if(cachedM!==m){cachedM=m;ldiv={};}
 for(let r=1;r<=(extended?32:12);r++)for(let h=1;h<=4;h++){const L=m-h-r,P=c-h-r,ld=ldiv[L]??(ldiv[L]=div(L));for(const a of div(P)){const b=P/a;if(a<2||b<2||a>=L||b>=L)continue;const ell=Math.ceil(L/a);if(ell>b||ld.some(d=>d<=a&&L/d<=b))continue;if(r===1)return [h,r,a,b,ell,0];const q=(extended?prevpp:prev)[ell-1];if(q>=2&&r<=q+1&&b<=q*q)return [h,r,a,b,ell,q];if(r===2){let cap=17,cl=3;while(cap<b){cap*=17;cl*=3;}if(ell>cl)return [h,r,a,b,ell,-1];}}}return null;}
 let counts={one:0,plane:0,paley:0,unresolved:0},extra={primePower:0,largerPalettePrime:0,largerPalettePrimePower:0,unresolved:0},hist={},witnesses=[],residuals=[],seen=new Set();
 for(const [m,first,last] of rows){if(!(m>=3531&&m<=14302&&first>25*m&&last<512*m&&(last-first)%6===0&&(first-m)%3===0))throw Error("progression");for(let c=first;c<=last;c+=6){const key=m+":"+c;if(seen.has(key))throw Error("duplicate");seen.add(key);const old=search(m,c,false);if(old){counts[old[5]===0?"one":old[5]>0?"plane":"paley"]++;continue;}counts.unresolved++;const w=search(m,c,true);if(!w){extra.unresolved++;residuals.push([m,c]);continue;}const [h,r,a,b,ell,q]=w,L=m-h-r;if(c!==h+r+a*b||a<2||b<2||a>=L||b>=L||ell!==Math.ceil(L/a)||ell>b||div(L).some(d=>d<=a&&L/d<=b))throw Error("witness");if(q<2||!pp[q]||q>=ell||r>q+1||b>q*q)throw Error("field");let base=pp[q],v=q,degree=0;while(v%base===0){v/=base;degree++;}if(v!==1||spf[base]!==base)throw Error("prime power");if(r<=12&&degree===1)throw Error("not new");extra[r<=12?"primePower":degree===1?"largerPalettePrime":"largerPalettePrimePower"]++;hist[q]=(hist[q]||0)+1;witnesses.push([m,c,h,r,a,b,ell,q,base,degree]);}}
 if(seen.size!==253144||counts.one!==159334||counts.plane!==78486||counts.paley!==2938||counts.unresolved!==12386)throw Error("baseline mismatch");
 return {elapsed_ms:Date.now()-start,progressions:rows.length,pairs:seen.size,counts,extra,hist,witnesses,residuals};
}
const out=solve(readFileSync(new URL("../finite-low-bridge-20261208/finite-gaps.csv",import.meta.url),"utf8"));
const {witnesses,residuals,...summary}=out;
console.log(JSON.stringify(summary));
if(process.argv.includes("--full"))console.log(JSON.stringify({witnesses,residuals}));
