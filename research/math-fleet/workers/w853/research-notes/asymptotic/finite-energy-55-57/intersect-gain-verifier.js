"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const a=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),g0=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
const n=a.n,L=a.L;if(a.n!==g0.N||L!==g0.L)throw Error("incompatible inputs");
if(g0.local==="all"||g0.joined){console.log(JSON.stringify({n,L,accepted:true,additional:[]}));return;}
const inp=require("./inputs-58-60.json"),row=inp.records.find(r=>r.order===n),tag=n===57?"57-57":"55-56",m=require("./medium-"+tag),q=m.q,energy=q(L,n*n),natural=BigInt(g0.upper);
const local=require("./lattice-small-high").lowerPanel(n,...a.spec,row,{onlyIngredients:true});
const price=require("./local-direct-score-dual").fixedComparison(n,L,local);
const shell=[1700,2000,2400,2900,3500,4200,4800,5400].filter(b=>n*n*b<=100000*L).at(-1),group=require("./variance-"+tag+"-"+shell+".json"),rv=group.rows.find(v=>v.n===n),jv=group.jointRows.find(v=>v.n===n),sh=q(inp.mediumShape.minimumRawOverlap,1000000000);
function cell(lo,hi){
 const bins=a.failures.filter(v=>v.rawMinimum<=hi);if(!bins.length)return {lo,hi,kind:"local"};
 const gm=Math.max(...bins.map(v=>v.gainMinimum))+1,im=price.bound(lo,hi,gm,"empty");
 if(im.positive)return {lo,hi,kind:"empty",gm,witness:im.witness};
 const p=price.bound(lo,hi,gm,"capacity"),j=price.bound(lo,hi,gm,"joint");
 const idx=rv.breaks.findIndex((h,z)=>z>0&&rv.breaks[z-1]*10000<=lo&&hi<=h*10000);if(idx<0)throw Error("cross-tier input");
 const cg=Math.max(p.lower,rv.raw[idx]),jg=Math.max(j.lower,jv.raw[idx]);
 let best=0,degree=0;for(const d of [11,12,10,13,14,9,8]){
  const z=m.cell(n,d,sh,energy,energy,q(lo,1000000),q(hi,1000000),q(cg,1000000),q(jg,1000000));
  const v=Number(z.endpoint[0]*10000000n/z.endpoint[1]);if(v>best){best=v;degree=d;}if(BigInt(best)*100000n>natural)break;
 }
 return {lo,hi,kind:BigInt(best)*100000n>natural?"direct":"open",gm,cg,jg,degree,best};
}
const additional=[];for(const z of g0.cells.filter(v=>!v[4])){
 let x=z[0];while(x<z[1]){const h=Math.min(z[1],x+10000),v=cell(x,h);
 if(v.kind==="open"&&h-x>2500){for(let p=x;p<h;p+=2500)additional.push(cell(p,Math.min(h,p+2500)));}else additional.push(v);x=h;}}
console.log(JSON.stringify({n,L,accepted:additional.every(v=>v.kind!=="open"),additional}));
