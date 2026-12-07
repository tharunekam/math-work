"use strict";
const fs=require("node:fs"),qmul=1000000n;
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),N=input.n,L=input.L,tag=N===57?"57-57":"52-52";
const mod=require("./medium-"+tag),q=mod.q,inp=require("./inputs-58-60.json"),g=BigInt(require("../../arithmetic/natural-normalized-21-169.json").rows.find(v=>v.order===N).normalizedUpper);
if(!input.failures.length){console.log(JSON.stringify({N,L,local:"all",cells:[]}));return;}
const minRaw=Math.min(...input.failures.map(x=>x.rawMinimum)),sh=[1700,2000,2400,2900,3500,4200,4800,5400].filter(x=>L*100000>=N*N*x).at(-1);
if(!sh)throw Error("outside direct range");
const prices=require("./variance-"+tag+"-"+sh+".json"),va=prices.rows.find(v=>v.n===N),vj=prices.jointRows.find(v=>v.n===N);
if(va.qlo*N*N>L*100000||va.qhi*N*N<L*100000||vj.qlo!==va.qlo||vj.qhi!==va.qhi||va.breaks.toString()!==vj.breaks.toString()||va.unit!==1000000||vj.unit!==1000000)throw Error("prices domain");
const D=N===57?[12,13,14,10,11,9,8]:[11,12,10,13,14,9,8],cells=[],a=q(L,N*N),shape=q(inp.mediumShape.minimumRawOverlap,1000000000);
function checkCell(lo,hi,rg,jg){
 let best=0,at=null;for(const d of D){const y=mod.cell(N,d,shape,a,a,q(lo,1000000),q(hi,1000000),q(rg,1000000),q(jg,1000000));const v=Number(y.endpoint[0]*10000000n/y.endpoint[1]);if(v>best){best=v;at=d;}if(BigInt(best)*100000n>g)break;}return [lo,hi,best,at,BigInt(best)*100000n>g];
}
let tight=null;
for(let j=1;j<va.breaks.length;j++){
 const lo=Math.max(minRaw,va.breaks[j-1]*10000),hi=Math.min(va.maxVariance,va.breaks[j]*10000);
 if(hi<lo)continue;const coarse=checkCell(lo,hi,va.raw[j],vj.raw[j]);if(coarse[4]||process.argv[3]==="coarse"){cells.push(coarse);continue;}
 if(!tight){const grid=Array.from({length:281},(_,i)=>i/4);tight=[require("./lattice-raw-price").pricesForVariance(N,L,grid),require("./lattice-joint-price").pricesForVariance(N,L,grid)];}
 const [v,w]=tight;for(let k=1;k<v.breaks.length;k++){const l=Math.max(lo,v.breaks[k-1]*10000),h=Math.min(hi,v.breaks[k]*10000);
 if(h<=l&&hi>lo||h<l)continue;cells.push(checkCell(l,h,Math.max(va.raw[j],v.raw[k]),Math.max(vj.raw[j],w.raw[k])));}
}
console.log(JSON.stringify({N,L,minRaw,upper:Number(g),unit:10000000,cells,joined:cells.every(v=>v[4])}));
