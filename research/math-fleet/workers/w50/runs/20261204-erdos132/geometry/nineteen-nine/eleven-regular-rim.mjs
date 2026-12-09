import {realCyclotomic} from '../../certificates/fourteen-core-through-24/polygon-real.mjs';
function ringTable(n, minPins, realCyclotomic, steps=Array.from({length:n>>1},(_,i)=>i+1), allowWeak=false,cap=9) {
 const {ct,mul,add,sub,rat,quotient}=realCyclotomic(n), one=rat([1],1), zero=rat([],1);
 const key=a=>a.p.join(',')+'/'+a.d, scale=(p,k)=>p.map(x=>x*k);
 const pins=Array.from({length:n},(_,i)=>({axis:2*i,b:one}));
 const labels=steps.map(k=>sub([2],ct(2*k)));
 const old=new Set(labels.map(x=>key(rat(x,1)))),budget=cap-old.size;
 if(minPins<=cap||(!allowWeak&&minPins-2*budget<3))throw Error('calibration does not follow');
 const dist=(p,q)=>{
  const a=p.b.p,b=q.b.p,u=p.b.d,v=q.b.d,den=u*u*v*v;
  if(!Number.isSafeInteger(den))throw Error('denominator overflow');
  return key(rat(sub(add(scale(mul(a,a),v*v),scale(mul(b,b),u*u)),scale(mul(mul(a,b),ct(p.axis-q.axis)),u*v)),den));
 };
 const options=[];let first=0,located=0;
 function consider(site){
  const strings=pins.map(q=>dist(q,site));if(strings.includes('/1'))return;
  const groups=new Map();let matches=0;
  for(const word of strings)if(old.has(word))matches++;else groups.set(word,(groups.get(word)||0)+1);
  const frequent=[...groups.values()].sort((a,b)=>b-a);
  if(matches+frequent.slice(0,budget).reduce((a,b)=>a+b,0)>=minPins)options.push(site);
 }
 for(let axis=0;axis<n;axis++){
  const cos=[...new Map(pins.map(p=>{let c=ct(axis-p.axis);return [c.join(','),c]})).values()],seen=new Set();
  for(let j=0;j<cos.length;j++)for(let i=0;i<j;i++)for(const u of labels)for(const v of labels){
   if(u===v)continue;
   const X=sub(u,v),Y=sub(cos[j],cos[i]),YY=mul(Y,Y);
   if(sub(sub(add(mul(X,X),YY),mul(mul(X,Y),cos[i])),mul(u,YY)).length)continue;
   first++;const b=quotient(X,Y),id=key(b);if(seen.has(id))continue;
   seen.add(id);located++;consider({axis,b});
  }
 }
 consider({axis:0,b:zero});
 return {n,pins,options,old,dist,first,located};
}
function countTwelve(table,missing) {
 const pins=table.pins.filter((_,i)=>i!==missing),old=table.old;
 let sites=[...pins,...table.options.filter(p=>{
  let newColors=new Set(pins.map(q=>table.dist(q,p)).filter(x=>!old.has(x)));return newColors.size<=3;
 })];const id=new Map();const get=x=>{if(!id.has(x))id.set(x,id.size);return id.get(x)};
 const rows=sites.map((p,i)=>sites.slice(0,i).map(q=>get(table.dist(p,q))));
 const freq=new Int16Array(id.size),sel=Array.from({length:pins.length},(_,i)=>i),counts={};
 for(const i of sel)for(const c of rows[i])freq[c]++;
 function search(j,C){
  counts[sel.length]=(counts[sel.length]||0)+1;
  for(let i=j;i<sites.length;i++){
   let k=0;for(const u of sel)if(!freq[rows[i][u]]++)k++;
   if(C+k<=9){sel.push(i);search(i+1,C+k);sel.pop();}
   for(const u of sel)freq[rows[i][u]]--;
  }
 }
 search(pins.length,old.size);return {missing,eligible:sites.length-pins.length,counts};
}
export {ringTable};
import {pathToFileURL} from "node:url";
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const rows=[];
for(let n=11;n<=19;n++){
 const t=ringTable(n,11,realCyclotomic);
 rows.push({n,first:t.first,located:t.located,external:t.options.length,n12:n===12?[-1,0].map(h=>countTwelve(t,h)):[]});
}
console.log(JSON.stringify(rows,null,2));

}
