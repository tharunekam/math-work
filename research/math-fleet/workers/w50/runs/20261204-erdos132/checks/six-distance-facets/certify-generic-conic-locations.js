'use strict';
function guardFactory(v,catalogue){
 const {add,sub,scale,times,key}=require('./certify-conic-spoke-elimination.js'),word=a=>a.map(BigInt),K=v.K.map(word),Q=word(v.Q);
 const abs=x=>x<0n?-x:x,ig=(a,b)=>b?ig(b,a%b):abs(a),prim=a=>{if(!a.length)return [];const d=a.reduce(ig,0n)*(a.at(-1)<0n?-1n:1n);return a.map(z=>z/d)};
 const shift=(p,h)=>[...Array(h).fill(0n),...p],gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length;a=prim(sub(scale(a,b.at(-1)),shift(scale(b,a.at(-1)),h)));}[a,b]=[b,a];}return a};
 function divide(a,b){let z=[];while(a.length>=b.length){const k=a.at(-1)/b.at(-1);if(k*b.at(-1)!==a.at(-1))throw Error('nonintegral divisor');const h=a.length-b.length;z=add(z,shift([k],h));a=sub(a,shift(scale(b,k),h));}if(a.length)throw Error('division remainder');return z;}
 const blockers=[Q,...K];for(let i=0;i<5;i++)for(let j=0;j<i;j++)blockers.push(sub(K[i],K[j]));blockers.push(...catalogue.map(z=>word(z.factor)));
 function nonzero(p){if(!p.length)throw Error('zero generic guard');const scaleFactor=p.reduce(ig,0n)*(p.at(-1)<0n?-1n:1n),parts=[];let a=prim(p);
   for(let i=0;i<blockers.length&&a.length>1;i++)for(;;){const g=gcd(a,blockers[i]);if(g.length<=1)break;
     parts.push({factor:g,blocker:i,quotient:divide(blockers[i],g)});a=divide(a,g);}
   if(key(a)!=='1')throw Error('uncovered exceptional algebraic condition '+key(a));
   let product=[scaleFactor];for(const r of parts){if(key(times(r.factor,r.quotient))!==key(blockers[r.blocker]))throw Error('blocker product');product=times(product,r.factor);}
   if(key(product)!==key(p))throw Error('generic condition product');return {p,scaleFactor,parts};
 }
 return nonzero;
}
function verify(f,v,catalogue,audit){
 const {add,sub,scale,times,key}=require('./certify-conic-spoke-elimination.js'),word=a=>a.map(BigInt),K=v.K.map(word),Q=word(v.Q),P=v.P.map(r=>r.map(word));
 const nonzero=guardFactory(v,catalogue);
 const data=audit(f,v),result=[],old=K.map(h=>scale(times(Q,h),9)),N=(x,y)=>add(add(times(x,x),times(x,y)),times(y,y));
 for(const r of data.rows){
   if(!r.site)throw Error('expected a Cramer site');const {D,X,Y,pins}=r.site,hs=r.word.split('').map(Number),fsh=hs.indexOf(5);
   if(!pins.every(i=>hs[i]===5)&&!pins.every(i=>hs[i]<5))throw Error('mixed unspecified radius among Cramer equations');
   if(!D.length)throw Error('degenerate Cramer system');
   const d2=times(D,D),guard=nonzero(D),common=fsh<0?null:N(sub(X,times(D,P[fsh][0])),sub(Y,times(D,P[fsh][1])));
   let repeated=null;
   if(r.status==='sixth-hue-degenerate'){
     if(fsh<0)throw Error('absent presumed sixth hue');
     repeated=!common.length?-1:old.findIndex(h=>key(common)===key(times(h,d2)));
     if(repeated===-1&&common.length)throw Error('sixth hue has no exact degeneracy');
   }else if(r.status!=='old-candidate'&&r.status!=='measured-candidate')throw Error('unclassified Cramer site');
   result.push({word:r.word,pins,det:D,x:X,y:Y,guard,d2,common,repeated,status:r.status});
 }
 const active=result.filter(r=>r.status==='measured-candidate'),conflicts=[];
 for(let i=0;i<active.length;i++)for(let j=0;j<i;j++){
   const a=active[i],b=active[j],diff=sub(times(a.common,b.d2),times(b.common,a.d2));if(diff.length)conflicts.push({a:a.word,b:b.word,guard:nonzero(diff)});
 }
 const accepted=result.filter(r=>r.repeated===null);let allowed=0;
 for(let subset=0;subset<2**accepted.length;subset++){
  const chosen=accepted.filter((_,j)=>(subset>>j)&1),words=new Set(chosen.map(r=>r.word));
  if(!conflicts.some(p=>words.has(p.a)&&words.has(p.b)))allowed=Math.max(allowed,chosen.length);
 }
 if(allowed!==data.maximum||allowed>3)throw Error('four surviving extra sites');
 return {idx:f.idx,allowed,result,conflicts};
}
module.exports=verify;
module.exports.guardFactory=guardFactory;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),cover=require('./certify-all-real-conic-parameters.js'),audit=require('./audit-conic-generic-locations.js'),
  families=read('seven-five-family-conics.json'),generic=read('seven-five-generic-conic-closure.json'),special=read('seven-five-special-conic-closure.json'),models=read('seven-five-conic-stars.json');
 const cases=families.map(f=>{const g=generic.find(x=>x.idx===f.idx),parts=cover(g,special.find(x=>x.idx===f.idx));return verify(f,models.find(x=>x.idx===f.idx),parts,audit)});
 const summary=cases.map(r=>({idx:r.idx,words:r.result.length,repetitions:r.result.filter(w=>w.repeated!==null).length,conflictingPairs:r.conflicts.length,nonzeroFactors:[...r.result.map(v=>v.guard),...r.conflicts.map(v=>v.guard)].reduce((n,v)=>n+v.parts.length,0),allowed:r.allowed}));console.log(JSON.stringify(process.argv.includes('--full')?cases:summary,(_,v)=>typeof v==='bigint'?String(v):v));
}

