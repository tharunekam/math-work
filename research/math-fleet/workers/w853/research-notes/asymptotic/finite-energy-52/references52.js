"use strict";
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const n=52,W=1000000000n,F=BigInt(n*n),floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const parent=path.resolve(__dirname,'../../arithmetic'),col=path.join(parent,'column-block-capacity'),groups=require(path.join(col,'transposition-panels')).groups(n),normal=require(path.join(parent,'natural-normalized-21-169.json')).rows.find(r=>r.order===n),P=BigInt(normal.permanent);
const geom=require(path.join(col,'four-block-certificate')),canonical=require(path.join(col,'tangent'));
const src=fs.readFileSync(path.join(col,'tangent.js'),'utf8'),signature='return {lower,scale:U*U};';assert(src.split(signature).length===2);const M={exports:{}};new Function('module','require',src.replace(signature,'return {lower,scale:U*U,slopes,logs};'))(M,s=>{assert.equal(s,'./four-block-certificate');return geom;});
const id=Array.from({length:n},(_,i)=>i);
function plane(f){const t=M.exports.makeTangent(f,groups,normal.permanent);assert(t);const base=Number(floor(W*t.lower(id),t.scale)),cost=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(floor(W*t.slopes[i]*(t.logs[j]-t.logs[i]),t.scale))));return {base,cost,lower:t.lower,scale:t.scale};}
function initial(){
 const raw=require(path.join(parent,'natural-occupancy-37-54.json')).find(r=>r.n===n);const mass=[0n,...raw.occupancyNumerators.map(BigInt)];assert(BigInt(raw.naturalPermanent)===P&&mass.reduce((a,b)=>a+b)===BigInt(n)*P);
 const nat={base:0,cost:Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>!i||!j?0:Number(floor(W*mass[i]*canonical.logBounds(BigInt(j),BigInt(i))[0],P*(1n<<70n)))))};
 return [nat,...[[],[1,3],[1,4],[1,5],[1,6],[2,4],[2,5],[2,6],[3,5],[3,6]].map(s=>{const f=id.slice();if(s.length)[f[s[0]],f[s[1]]]=[f[s[1]],f[s[0]]];return plane(f);})];
}
function features(L,local,cuts,planes){const input=require('./inputs-58-60.json'),h=require('./lattice-small-high').lowerPanel(n,...local.spec,input.records[0],{onlyIngredients:true}).f,c=require('./energy-costs-capacity').pricesForVariance(n,L),j=require('./energy-costs-joint').pricesForVariance(n,L);assert(c.w2.join()===j.w2.join()&&c.w3.join()===j.w3.join());
 const T=planes.map(p=>-Number(floor((BigInt(L)*W/(256n*F)-BigInt(p.base))*F,1000n)));
 const C=Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>{if(!i||!k||(i-k)**2+Math.abs(i-k)>L)return null;const d=BigInt(k-i),e=d*d;return[Number(c.w3[i]*e),-Number(c.w2[i]*e),-Number(2n*h[i]*d),-Number(2n*c.a[i]*d),-Number(2n*j.a[i]*d),-Number(2n*h[i]*d),...planes.map(z=>-Number(floor(BigInt(z.cost[i][k])*F,1000n)))];}));
 const tests=cuts.filter(v=>!v[6]).map(([lo,hi,b,g,cap,joint])=>[L*lo,-L*hi,-L*b,-L*cap,-L*joint,-L*g,...T]);return{C,tests};
}
function cover(L,rows,choices){const K=256*n*n,idx=rows.map((_,i)=>i);let active=idx,least=Infinity;for(const sel of choices){const [i,count,want]=sel;assert(active.includes(i));const z=plane(rows[i]),remain=[];let low=Infinity;for(const j of active){const f=rows[j];let s=z.base;for(let d=1;d<n;d++)if(f[d]!==d)s+=z.cost[d][f[d]];assert(Number.isSafeInteger(K*s));if(K*s>1e9*L){assert(BigInt(K)*z.lower(f)>BigInt(L)*z.scale);low=Math.min(low,s-Math.ceil(1e9*L/K));}else remain.push(j);}assert(active.length-remain.length===count&&low===want);least=Math.min(least,low);active=remain;}assert(active.length===0);return least;}
module.exports={initial,features,cover,plane};
