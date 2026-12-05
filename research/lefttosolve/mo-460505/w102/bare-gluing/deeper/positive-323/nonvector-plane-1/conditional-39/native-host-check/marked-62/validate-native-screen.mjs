import {nativeSupportScreen} from './native-support-screen.mjs';
function validateNativeScreen(make) {
 function plus(a,b){let z=0,k=1;while(a||b){z+=k*((a%3+b%3)%3);a=Math.floor(a/3);b=Math.floor(b/3);k*=3;}return z;}
 const neg=x=>plus(x,x),minus=(a,b)=>plus(a,neg(b)),rep=x=>Math.min(x,neg(x)),axis=(a,b)=>rep(minus(a,b));
 const H=Array.from({length:27},(_,i)=>i),dirs=H.filter(x=>x>0&&x===rep(x));
 const rows=dirs.flatMap(d=>H.filter(t=>t!==d&&t!==neg(d)).map(t=>{
  const signed=Object.fromEntries(dirs.map(a=>[a,0]));if(t)for(const a of [d,rep(plus(d,t)),rep(minus(d,t))])signed[a]=t;
  return {cells:dirs.map(a=>[a,signed[a]])};
 }));
 const trials={positive:0,invalid_coset:0,incompatible_line:0,transversal:0};
 const P=Array.from({length:27},(_,j)=>j%3+27*Math.floor(j/3));
 const Q=Array.from({length:27},(_,j)=>j*27);
 for(const m of rows){
  const screen=make([[m]]);
  function run(points,admitted) {
   const inside=new Uint8Array(2187),allowed=new Uint8Array(2187);for(const x of points)inside[x]=1;for(const x of admitted)allowed[x]=1;
   return screen({points,inside,allowed,state:new Int16Array(2187).fill(-1),axis,plus,minus,legal:()=>true,cascade:new Map(),implications:{}});
  }
  const t=m.cells.find(([d])=>d===1)[1];
  const first=run(P.slice(0,20),P);
  if(t===0){if(first.terminal||first.mandatory.some(x=>!P.includes(x)))throw Error('false rejection');trials.positive++;}
  else {if(!first.terminal)throw Error('failed intersecting line test');trials.incompatible_line++;}
  if(!run(H.slice(0,6),H).terminal)throw Error('missed 4-in-coset');trials.invalid_coset++;
  const tr=run(Q.slice(0,20),Q);if(tr.terminal||tr.mandatory.length)throw Error('transversality');trials.transversal++;
 }
 return trials;
}
const out=validateNativeScreen(nativeSupportScreen);
if(out.positive!==253 || out.invalid_coset!==325 || out.incompatible_line!==72 || out.transversal!==325)throw Error('Unexpected coverage.');
console.log(JSON.stringify(out));
