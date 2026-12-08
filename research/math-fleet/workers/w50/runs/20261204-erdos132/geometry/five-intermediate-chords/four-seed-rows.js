'use strict';
const fs=require('node:fs'),{fourSeedPencil,fourSeedRows}=require('./four-seed-pencil.js'),m=require('./cover-4.json').terminal[process.argv.includes('--triangle')?0:1],j=Number(process.argv[2]),B=fourSeedPencil(m,j,process.argv.includes("--swap")),res=[];
for(let i=0;i<B.records.length;i+=120)res.push(...fourSeedRows(B,i,120).result);
const factors=new Map(),wild=res.filter(x=>x.wild).map(z=>z.id);
for(const row of res)for(const f of row.factors||[]){if(!factors.has(f))factors.set(f,[]);factors.get(f).push(row.id);}
const brief={j,...(process.argv.includes("--triangle")?{triangle:true}:{}),...(process.argv.includes("--swap")?{swap:true}:{}),known:B.n,words:B.records.length,at:37,wild,largest:Math.max(0,...[...factors.values()].map(q=>q.length))+wild.length,qualifying:[...factors].filter(([f,ids])=>ids.length+wild.length>=10).map(([f,ids])=>[f,[...wild,...ids]]),records:res};
if(process.env.OUTDIR)fs.writeFileSync(process.env.OUTDIR+'/'+j+'.json',JSON.stringify(brief)+'\n');else console.log(JSON.stringify(brief));
