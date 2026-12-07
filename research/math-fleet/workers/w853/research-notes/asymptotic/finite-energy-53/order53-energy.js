"use strict";
const fs=require("node:fs"),cp=require("node:child_process"),assert=require("node:assert/strict"),n=53,L=Number(process.argv[2]),G=1193141364729n;
const js=(file,...args)=>JSON.parse(cp.execFileSync(process.execPath,['--max-old-space-size=200','--max-semi-space-size=2',file,...args.map(String)],{encoding:'utf8',maxBuffer:32000000})),write=(name,v)=>fs.writeFileSync(name,JSON.stringify(v));
const gram=require("./primitive-gram53").gram(n);
function local(mode,past=false){
 const m=require('./small-fine-probe-53'),a=Math.floor(100000*L/(n*n)),b=a+1,p=m.prepare(m.q(a,100000),m.q(b,100000)),spec=[a,b,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1],rec=require('./inputs-58-60.json').records[0],h=require('./lattice-small-high').lowerPanel(n,...spec,rec,{onlyIngredients:true}).f;
 const w={n,L,spec};write('local-'+L+'.json',w);
 const primary=require(past?'./past-assignment':'./primitive-assignment');write('primitive-local-price-'+L+'.json',primary.table(n,L,gram,h));
 if(mode==='dense'){const strong=require(past?'./past-assignment65':'./primitive-assignment65');write('primitive-local65-price-'+L+'.json',strong.table(n,L,gram,h));}
 const v=js(mode==='dense'?'dense-local-primitive54.js':'local-primitive-54.js',L,'local-'+L+'.json');assert(v.n===n&&v.L===L&&v.spec.join()===spec.join());return v;
}
function checkDirect(raw){assert(raw.N===n&&raw.L===L&&raw.joined&&BigInt(raw.upper)===G);let cursor=0,best=Infinity;for(const [lo,hi,value,deg,ok] of raw.cells){assert(lo===cursor&&hi>=lo&&ok&&BigInt(value)*100000n>G);best=Math.min(best,value);cursor=hi;}assert(cursor===617928);return best;}
function full(){
 if(L<=42){const v=js('coarse-small-panel.js',n,L,L);assert(v.length===1&&v[0][0]===n&&v[0][1]===L&&v[0][2]>0);return [L,'local',v[0][2]];}
 if(L<=54){const v=local(L>=52?'dense':'ordinary',L===54);assert(v.failures.length===0&&v.audit.length>0);return [L,'priced local',Math.min(...v.audit.map(z=>z[5]))];}
 if(L<=70){
  const v=local(L<=62?'dense':'ordinary');write('priced-local-'+L+'.json',v);const price=require('./past-assignment').table(n,L,gram);write('primitive-price-'+L+'.json',price);
  const cuts=js('threshold-grid.js',L),start=Math.min(...v.failures.map(c=>c.rawMinimum));let next=start;
  for(const row of cuts){assert(row[0]===next&&row[1]>next&&row[4]<8000000&&row[5]<8000000);next=row[1];}assert(next===617928);
  const info=require('./order53-selections.json')[L],t=require('./tangent-references53'),inputs=t.features(L,v,cuts,t.initial()),rows=[];
  const e=require('./standard-enumeration').enumerate(n,L,inputs.C,inputs.tests,info.directions,gram,require('./exact-energy-path').visit,require('./past-gram').context,(f)=>rows.push(f.slice()));
  assert(e.leaves===info.leaves&&e.visits===info.visits);const slack=t.cover(L,rows,info.planes);
  return [L,'enumeration and tangents',e.cells,e.directions,e.visits,e.leaves,info.planes.length,slack];
 }
 if(L<=74){
  const v=local('ordinary');write('primitive-local-'+L+'.json',v);cp.execFileSync(process.execPath,['order54-prices.js',String(L),'joint']);const h=js('joint-primitive-cells.js',L,1250);
  assert(h.accepted&&h.n===n&&h.L===L&&BigInt(h.natural)===G&&h.max===617928);let cursor=Math.max(0,h.start),best=Infinity;
  for(const a of h.cells){assert(a[0]===cursor&&a[1]>=a[0]);cursor=a[1];if(a[2]==='empty')continue;assert(a[2]==='proved'&&BigInt(a[4])*100000n>G);best=Math.min(best,a[4]);}assert(cursor===h.max);return [L,'conditional direct',best];
 }
 write('all-raw.json',{n,L,failures:[{rawMinimum:0}]});
 const price=L<=138;if(price)cp.execFileSync(process.execPath,['order54-prices.js',String(L),'plain']);
 return [L,price?'direct with primitive prices':'direct',checkDirect(js(price?'direct-primitive-54.js':'energy-reflected-direct.js','all-raw.json','coarse'))];
}
assert(Number.isInteger(L)&&L>=2&&L<=150&&L%2===0);console.log(JSON.stringify(full()));
