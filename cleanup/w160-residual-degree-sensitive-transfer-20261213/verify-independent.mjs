// Independent edge-list and ordered-vertex-pair replay of every archived row.
import {readFileSync} from 'node:fs';
function second(source,graph,expected){
 const rows=source.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3);
 if(rows.length!==524)throw Error("count");
 for(let i=0;i<rows.length;i++){
   const x=rows[i].match(/\d+/g).map(BigInt);
   if(x.length!==33)throw Error("shape");
   const n=x[0],u=x.slice(1,17),v=x.slice(17);
   let ee=0n,sp=0n,es=[];
   for(const t of [u,v]){
     const d=Array(16).fill(0n);
     let e=0n;
     for(const [a,b] of graph.edges){d[a]+=t[b];d[b]+=t[a];e+=2n*t[a]*t[b]}
     ee+=e;es.push(e);
     for(let a=0;a<16;a++)for(let b=0;b<16;b++)if(t[b]>0n&&d[a]-d[b]>sp)sp=d[a]-d[b];
     if(t.reduce((a,b)=>a+b,0n)*2n!==n)throw Error("mass");
   }
   // With denominator 100 n^2 487^2, evaluate the three terms separately.
   const k=n*487n;
   const allowed=8n*k*k;
   const cost=100n*ee*487n**2n+500n*sp*k+625n*n*n;
   const q=expected.rows[i];
   if(allowed<cost||q.index!==i||BigInt(q.denominator)!==n||BigInt(q.leftScore)!==es[0]||BigInt(q.rightScore)!==es[1]||BigInt(q.spread)!==sp||BigInt(q.radiusSlack)!==allowed-cost||BigInt(q.radiusSlackDenominator)!==100n*k*k)throw Error("mismatch "+i);
 }
 return {independentIntegerRows:rows.length,mismatches:0};
}
console.log(JSON.stringify(second(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')),JSON.parse(readFileSync(process.argv[4],'utf8')))));
