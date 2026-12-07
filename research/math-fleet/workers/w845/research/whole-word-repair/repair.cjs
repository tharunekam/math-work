'use strict';
function multiply(rows,H,skip=[]) {
  let p=new Int32Array(H+1);p[0]=1;
  for(let w=1;w<=9;w++)if(!skip.includes(w)){
    const q=p.slice();for(let j=1;j*w<=H;j++)for(let n=j*w;n<=H;n++)q[n]+=rows[w][j]*p[n-j*w];
    p=q;
  }
  return p;
}
function repair(initial,D,H,opt={}) {
 if(3*(D+1)<=H)throw Error('triple corrections not supported');
 let sd=opt.seed||1;const rng=()=>{sd=(Math.imul(sd,1664525)+1013904223)>>>0;return(sd+.5)/4294967296;};
 const rows=[null,...initial.map((s,i)=>[1,...Array.from({length:Math.floor(H/(i+1))},(_,j)=>j<s.length?(s[j]==='+'?1:-1):(rng()<.5?1:-1))])];
 const co=[null,...Array.from({length:9},(_,i)=>multiply(rows,H-D-1,[i+1]))];
 const pair=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>i===j||!i||!j?null:multiply(rows,Math.max(0,H-2*D-2),[i,j])));
 const b0=multiply(rows,H),at=Array.from({length:H+1},(_,d)=>Array.from({length:9},(_,i)=>i+1).filter(w=>d%w===0));
 if(b0.slice(0,D+1).some(v=>Math.abs(v)>1))throw Error('seed prefix');
 const B=opt.beam||360,L=opt.look||48, heat=opt.noise||.55;
 let bank=[{b:b0,ed:[],path:[],touched:false}],high=D,best=null,visits=0,counts=[];
 function reconstruct(q,d){
   const r=rows.map(x=>x&&x.slice());for(const [k,w]of q.ed)r[w][k/w]*=-1;
   const c=multiply(r,d);
   if(c.some(v=>Math.abs(v)>1)||c.some((v,i)=>v!==q.b[i]))throw Error('raw product disagrees');
   return {unshifted_through:d,rows:r.slice(1).map((v,i)=>v.slice(1,Math.floor(d/(i+1))+1).map(k=>k===1?'+':'-').join('')),coefficients:Array.from(c)};
 }
 for(let d=D+1;d<=H;d++){
   const groups=at[d],len=H-d+1;
   const choices=[];
   for(let mask=0;mask<2**groups.length;mask++){
     const flips=groups.filter((_,j)=>mask>>j&1),delta=new Int32Array(len);
     for(const w of flips){const v=-2*rows[w][d/w];for(let n=0;n<len;n++)delta[n]+=v*co[w][n];}
     for(let i=0;i<flips.length;i++)for(let j=0;j<i;j++){
       const w=flips[i],u=flips[j],v=4*rows[w][d/w]*rows[u][d/u];
       for(let n=d;n<len;n++)delta[n]+=v*pair[w][u][n-d];
     }
     choices.push({flips,delta});
   }
   let kids=[];
   for(const parent of bank){
     const adj={};
     for(const w of groups){
       const v=new Int32Array(len);for(const [e,u]of parent.ed)if(w!==u&&d+e<=H){
         const c=4*rows[w][d/w]*rows[u][e/u];
         for(let j=e;j<len;j++)v[j]+=c*pair[w][u][j-e];
       }adj[w]=v;
     }
     for(const op of choices){
       if(Math.abs(parent.b[d]+op.delta[0])>1)continue;
       if(d===opt.mustChangeAtOrBefore&&!parent.touched&&!op.flips.length)continue;
       const b=parent.b.slice();for(let j=0;j<len;j++)b[d+j]+=op.delta[j];
       for(const w of op.flips)for(let j=D+1;j<len;j++)b[d+j]+=adj[w][j];
       let loss=0;
       for(let j=1;j<len;j++){
         const e=Math.max(0,Math.abs(b[d+j])-1);
         const wt=1/(1+j/(opt.scale||15))*(j<=L?1:.15);
         loss+=wt*Math.log1p(e*e);
       }
       const sc=loss+heat*Math.log(-Math.log(rng()));
       const ed=parent.ed.concat(op.flips.map(w=>[d,w]));
       kids.push({b,ed,sc,touched:parent.touched||op.flips.length>0});visits++;
     }
   }
   if(!kids.length)break;kids.sort((x,y)=>x.sc-y.sc);
   bank=[];const seen=new Set;
   for(const q of kids){
     const key=q.b.slice(d+1).join(',')+(H-d>D?'|'+q.ed.filter(([e])=>e<=H-d).map(x=>x.join('/')).join(','):'');
     if(seen.has(key))continue;seen.add(key);bank.push(q);if(bank.length>=B)break;
   }
   counts.push([d,kids.length,bank.length]);high=d;
   if(high>=136)best=reconstruct(bank[0],d);
 }
 return{D,H,opt,high,visits,counts,best};
}
module.exports={repair};
if(require.main===module){const fs=require('node:fs'),initial=JSON.parse(fs.readFileSync(process.argv[2],'utf8')).rows;console.log(JSON.stringify(repair(initial,+process.argv[3],+process.argv[4],JSON.parse(process.argv[5]||'{}'))));}
