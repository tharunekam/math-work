'use strict';
const P=require('./projection.js'),F=require('./one-old-special.js');
const {gcd,mul,sub,quo,key}=P;
const parse=s=>s?s.split(',').map(BigInt):[];
function group(rows){
 const by=new Map();
 for(const r of rows){if(!by.has(r.p))by.set(r.p,[]);by.get(r.p).push(r)}
 const groups=[];
 function divides(p,f){return gcd(p,f).length===p.length}
 for(const [f,list] of by){
   const p=parse(f),palettes=[];
   for(const r of list){
     const n=r.v.map(parse),d=parse(r.c[0]);
     if(palettes.some(s=>s.n.length===n.length&&n.every(a=>s.n.some(b=>divides(p,sub(mul(a,s.d),mul(b,d)))))))continue;
     palettes.push({n,d,r});groups.push(r);
   }
 }
 return groups;
}
module.exports={group,parse};