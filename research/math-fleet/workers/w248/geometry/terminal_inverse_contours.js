#!/usr/bin/env node
'use strict';

// Tree of native hexagons in the projective modular Cayley graph.
// Edge colors: 2 = farthest set, 1 = one-neighbor boundary, 0 = elsewhere.
// A translation-neighbor flag 3 records a color-2 vertex with color-2 rotation mate.
let limit = 20;
const infinity = 1000000;
const encode = (a,b,x,y) => ((3*a+b)*4+x)*4+y;
const flag = (a,b) => a===2 && b===2 ? 3 : a;

function validDart(a,b,left,right) {
  const neighbors = [b,Math.min(2,left),Math.min(2,right)];
  if (a===0) return !neighbors.includes(2);
  if (a===2) return neighbors.includes(1) && !neighbors.includes(0);
  return neighbors.includes(2) && neighbors.includes(0) && !(left===3 && right===3);
}

function transitions(forbidFullFace) {
  const rows = Array.from({length:144},()=>[]);
  for (let a=0;a<3;a++) for (let b=0;b<3;b++)
  for (let x=0;x<4;x++) for (let y=0;y<4;y++) {
    const row = rows[encode(a,b,x,y)];
    for (let c=0;c<3;c++) for (let d=0;d<3;d++)
    for (let e=0;e<3;e++) for (let f=0;f<3;f++) {
      if (forbidFullFace && [a,b,c,d,e,f].every(t=>t===2)) continue;
      if (!validDart(a,b,x,flag(f,e)) || !validDart(b,a,y,flag(c,d))) continue;
      row.push([encode(c,d,flag(b,a),flag(e,f)),encode(e,f,flag(d,c),flag(a,b))]);
    }
  }
  return rows;
}

function table() {
  return Array.from({length:144},()=>new Int32Array(limit+1).fill(infinity));
}

function boundaryTable(k) {
  limit=k;
  const forbidFullFace=false;
  const rows = transitions(forbidFullFace);
  let old = table();
  // The edge and its entire descendant half-tree are zero at depth zero.
  for (const x of [0,1]) for (const y of [0,1]) old[encode(0,0,x,y)][0]=0;
  for (let depth=1;depth<=100;depth++) {
    const next = table();
    let changes=0;
    for (let z=0;z<144;z++) {
      const pair=Math.floor(z/16),a=Math.floor(pair/3),b=pair%3;
      const high=Number(a===2)+Number(b===2);
      const low=Number(a===1)+Number(b===1);
      for (const [i,j] of rows[z]) {
        for (let u=0;u<=limit-high;u++) {
          if (old[i][u]===infinity) continue;
          for (let v=0;v<=limit-high-u;v++) {
            const cost=old[i][u]+old[j][v]+low;
            const k=high+u+v;
            if (cost<next[z][k]) next[z][k]=cost;
          }
        }
      }
      for (let k=0;k<=limit;k++) if(next[z][k]!==old[z][k]) changes++;
    }
    if (!changes) return next;
    old=next;
  }
  throw Error('No finite fixed point reached');
}


// Reconstruct the finite connected negative contours from either central reflection type.
function negativeContours(maxF, exteriorLimit=maxF-1){
 const D=boundaryTable(Math.ceil(maxF/2)+1),canon=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m;
 const I=[1,0,0,1],S=[0,1,-1,0],T=e=>[1,e,0,1];
 const mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const rho=m=>mul(S,canon([m[0],-m[1],-m[2],m[3]]));
 const flag=(a,b)=>a===2&&b===2?3:a,enc=(a,b,u,v)=>((a*3+b)*4+u)*4+v;
 function ok(a,b,u,v){const ns=[b,Math.min(2,u),Math.min(2,v)];return a===0?!ns.includes(2):a===2?ns.includes(1)&&!ns.includes(0):ns.includes(2)&&ns.includes(0)&&!(u===3&&v===3);}
 const key=A=>A.map(m=>m.join(',')).sort().join(';'),memo=new Map;
 function roots(eps){const C=mul(S,T(eps)),E=mul(mul(C,S),T(eps));return[C,E];}
 function rec(z,k,budget,eps){const mk=[z,k,budget,eps].join('/');if(memo.has(mk))return memo.get(mk);
  const pair=z>>4,a=Math.floor(pair/3),b=pair%3,u=(z>>2)%4,v=z%4,hh=(a===2)+(b===2),p=(a===1)+(b===1),o=new Map;
  if(budget<D[z][k])return [];if(k===0)return budget===D[z][k]?[[]]:[];if(a===0&&b===0)return [];const [C,E]=roots(eps);
  for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){
   if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
   const i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));
   for(let h=0;h<=k-hh;h++){const l=k-hh-h;for(let px=D[i][h];px<=budget-p-D[j][l];px++){
   for(const x of rec(i,h,px,-eps))for(const y of rec(j,l,budget-p-px,-eps)){const F=[...(a===2?[I]:[]),...(b===2?[S]:[]),...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))];o.set(key(F),F);}}}
  }const outs=[...o.values()];memo.set(mk,outs);return outs;
 }
 const total=new Map;const add=F=>{total.set(key(F),F);};let passed=0;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){
 if(!ok(a,b,flag(f,e),flag(f,e))||!ok(b,a,flag(c,d),flag(c,d)))continue;if(a===0&&b===0)continue;
 const h=(a===2)+(b===2),lo=(a===1)+(b===1),i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));const [C,E]=roots(1);
 for(let g=0;2*g+h<=maxF;g++){const h2=(maxF-h)/2-g;if(!Number.isInteger(h2))continue;
 for(let p1=D[i][g];2*(p1+D[j][h2])+lo<=exteriorLimit;p1++)for(let p2=D[j][h2];2*(p1+p2)+lo<=exteriorLimit;p2++){
 for(const x of rec(i,g,p1,-1))for(const y of rec(j,h2,p2,-1)){const v=[...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))],F=[...(a===2?[I]:[]),...(b===2?[S]:[]),...v,...v.map(m=>canon([m[0],-m[1],-m[2],m[3]]))];add(F);}
 }}}
 for(let a=0;a<3;a++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){
 if(!ok(a,a,flag(c,d),flag(e,f)))continue;const h=2*(a===2),lo=2*(a===1),i=enc(c,d,flag(a,a),flag(d,c)),j=enc(e,f,flag(a,a),flag(f,e));
 for(let g=0;2*g+h<=maxF;g++){let h2=(maxF-h)/2-g;if(!Number.isInteger(h2)||h2<0)continue;
 for(let p1=D[i][g];2*(p1+D[j][h2])+lo<=exteriorLimit;p1++)for(let p2=D[j][h2];2*(p1+p2)+lo<=exteriorLimit;p2++){
 const [C]=roots(1),[E]=roots(-1);for(const x of rec(i,g,p1,-1))for(const y of rec(j,h2,p2,1)){
 const small=[...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))],F=[...(a===2?[I,S]:[]),...small,...small.map(rho)];add(F);}
 }}}
 return [...total.values()];
}
// Test the conjugacy necessary for any inverse-closed left translate.
function inverseCandidates(raw){
 const can=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m, inv=m=>can([m[3],-m[1],-m[2],m[0]]);
 const mul=(a,b)=>can([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const A=raw.map(x=>mul(inv(raw[0]),x)), trace=a=>a[0]+a[3],tr=a=>Math.abs(trace(a));
 const cols=(M,N)=>{const [a,b,c,d]=M,[e,f,g,h]=N;return [[a-e,-g,b,0],[-f,a-h,0,b],[c,0,d-e,-g],[0,c,-f,d-h]];};
 const det3=([a,b,c],[d,e,f],[g,h,i])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
 function solve(rr){for(let u=0;u<rr.length;u++)for(let v=0;v<u;v++)for(let w=0;w<v;w++){const rows=[rr[u],rr[v],rr[w]],vec=[0,1,2,3].map(j=>(j%2?-1:1)*det3(...rows.map(q=>q.filter((_,i)=>i!==j))));if(vec.every(v=>!v))continue;return rr.every(row=>row.reduce((a,x,i)=>a+x*vec[i],0)===0)?vec:null;}return "multiple";}
 const count={trace:0,pairs:0,conj:0,all:0,square:0},out=[];
 let ab;for(const a of A)for(const b of A)if(!ab&&tr(a)>2&&tr(b)>2&&String(mul(a,b))!==String(mul(b,a)))ab=[inv(a),inv(b)];if(!ab)throw Error('two reference hyperbolics missing');
 const Ms=A.map(inv),ref=Ms.map(tr).sort((a,b)=>a-b).join(',');
 for(const b0 of A){const Bs=A.map(b=>mul(b,inv(b0)));if(Bs.map(tr).sort((a,b)=>a-b).join(',')!==ref)continue;count.trace++;
 for(const b1 of Bs)for(const b2 of Bs){if(tr(b1)!==tr(ab[0])||tr(b2)!==tr(ab[1]))continue;count.pairs++;const correct=(m,n)=>trace(m)===trace(n)?n:n.map(x=>-x),g=solve([...cols(ab[0],correct(ab[0],b1)),...cols(ab[1],correct(ab[1],b2))]);if(g==="multiple")throw Error("ambiguous rank");if(!g)continue;count.conj++;
 const works=(x,y)=>{const v=mul(x,g),w=mul(g,y);return ''+v===''+w;};
 if(!Ms.every(x=>Bs.some(y=>works(x,y))))continue;count.all++;
 const gg=mul(g,g),goal=inv(b0);if(![0,1,2,3].every(i=>[0,1,2,3].every(j=>gg[i]*goal[j]===gg[j]*goal[i])))continue;count.square++;out.push({g,b0,A});
 }}return {count,out};
}

module.exports={negativeContours,inverseCandidates,boundaryTable};
if(require.main===module){
const expected=[8,4,20,8,98];
for(let n=16;n<=20;n++){
  const candidates=negativeContours(n);
  if(candidates.length!==expected[n-16]) throw Error('contour count at '+n);
  let failed=0, survivors=0;
  for(const candidate of candidates){
    const line=inverseCandidates(candidate);
    if(line.count.all!==0) survivors++;
    if(line.out.length) failed++;
  }
  if(survivors!==0||failed!==0) throw Error('inverse translate requires examination');
  console.log(JSON.stringify({high:n,negative_reflected_contours:candidates.length,projective_conjugacy_survivors:survivors}));
}

}
