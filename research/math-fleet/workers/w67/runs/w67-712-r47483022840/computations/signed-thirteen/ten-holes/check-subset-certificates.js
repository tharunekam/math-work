"use strict";
const {canonical,tenHoleMatchings,ordinaryIntervalProof}=require("./matching-terminal");
const expected=require("./subset-certificates.json");
function integerRows(holes){
 const N=13,full=8191,pc=new Uint8Array(full+1);for(let m=1;m<=full;m++)pc[m]=pc[m&(m-1)]+1;
 const cap=(n,h)=>{switch(n){case 0:case 1:case 2:return -h;case 3:return (h?0:1)-h;case 4:return 3-h;case 5:return 7-h;case 6:return 14-h;case 7:return (h?23:22)-h;case 8:return Math.min(36,34+h)-h;case 9:return Math.min(54,48+2*h)-h;case 10:return [66,68,70,72,74,73,75][Math.min(h,6)]-h;case 11:return [89,92,94,96,98,100,100,101,101,102][Math.min(h,9)]-h;case 12:return Math.min(124,136-h);case 13:return 161;}};
 const hset=new Set(holes),vars=[],rows=[],val=new Int8Array(286).fill(-1),trace=[];
 for(let t=0;t<=full;t++)if(pc[t]===3&&!hset.has(t))vars.push(t);
 const members=(u,contains)=>vars.flatMap((t,i)=>(contains?(t&u)===u:(t&u)===t)?[i]:[]);
 for(let v=0;v<N;v++){const u=1<<v,c=holes.filter(t=>(t&u)===u).length,d=37+Number(v<2)+c;rows.push({lo:d,hi:d,vars:members(u,true),name:"degree "+u});}
 for(let p=0;p<=full;p++)if(pc[p]===2){const m=pc[p&3],c=holes.filter(t=>(t&p)===p).length,q=m===2?-1:6+m;rows.push({lo:c+q,hi:c+q,vars:members(p,true),name:"pair "+p});}
 for(let U=0;U<=full;U++){const k=pc[U];if(k<3)continue;const m=pc[U&3],inside=holes.filter(t=>(t&U)===t).length,outside=holes.filter(t=>!(t&U)).length;const required=161-37*k+3*k*(k-1)+(k-2)*m-(m===2?9:0);
 rows.push({lo:Math.max(0,inside+required-cap(13-k,outside)),hi:inside+cap(k,inside),vars:members(U,false),name:"subset "+U});}
 return {rows,vars};let progress=true;while(progress){progress=false;for(const [index,row]of rows.entries()){let yes=0,unk=0;for(const q of row.vars){if(val[q]===1)yes++;else if(val[q]<0)unk++;}if(yes>row.hi||yes+unk<row.lo){trace.push({row:index,kind:"conflict",yes,unk,lo:row.lo,hi:row.hi});return {conflict:true,at:row.name,rows:rows.length,fixed:vars.filter((_,i)=>val[i]>=0).length,trace};}if(unk&&(yes===row.hi||yes+unk===row.lo)){const v=Number(yes+unk===row.lo),forced=[];for(const q of row.vars)if(val[q]===-1){val[q]=v;forced.push(vars[q]);}trace.push({row:index,kind:"force",value:v,triples:forced});progress=true;}}}
 return {conflict:false,rows:rows.length,fixed:vars.filter((_,i)=>val[i]>=0).length,trace};
}
function extractCertificate(rows,vars,trace){
 const bounds=new Map(),index=new Map(vars.map((t,i)=>[t,i]));
 function plus(a,b){if(!b)return;for(const [k,v]of b)a.set(k,(a.get(k)||0n)+v);}
 for(const t of trace){
   const row=rows[t.row];
   const upper=t.kind==="conflict"?t.yes>row.hi:t.value===0;
   const combination=new Map([[2*t.row+(upper?0:1),1n]]);
   for(const v of row.vars){const b=bounds.get(v);if(b&&b.value===Number(upper))plus(combination,b.c);}
   if(t.kind==="conflict"){
     const selected=Array.from(combination).sort((a,b)=>a[0]-b[0]).map(([id,v])=>{
       const sign=(id&1)?-1:1,r=rows[id>>1];return {source:r.name,sense:sign===1?"upper":"lower",multiplier:v.toString(),bound:sign===1?r.hi:-r.lo,variables:r.vars.map(i=>vars[i]),sign};
     });
     const coeff=new Map(vars.map(t=>[t,0n]));let rhs=0n;
     for(const r of selected){const v=BigInt(r.multiplier);rhs+=v*BigInt(r.bound);for(const t of r.variables)coeff.set(t,coeff.get(t)+v*BigInt(r.sign));}
     const lower=[...coeff.values()].reduce((s,x)=>s+(x<0n?x:0n),0n);
     if(lower<=rhs)throw Error("No strict separating inequality");
     return {selected,lower:String(lower),upper:String(rhs),gap:String(lower-rhs),nvars:vars.length};
   }
   for(const mask of t.triples){const i=index.get(mask);if(bounds.has(i))throw Error("Repeated forced triple");bounds.set(i,{value:t.value,c:combination});}
 }
 throw Error("No conflict");
}
const assert=require("node:assert/strict");for(const p of expected){const {rows,vars}=integerRows(p.holes),trace=ordinaryIntervalProof(p.holes).trace;assert.equal(canonical(p.holes),p.key);const cert=extractCertificate(rows,vars,trace);assert.deepEqual(cert.selected,p.selected);assert.equal(cert.gap,p.gap);console.log(JSON.stringify({orbit:p.key,rows:p.selected.length,strictGap:p.gap}));}
