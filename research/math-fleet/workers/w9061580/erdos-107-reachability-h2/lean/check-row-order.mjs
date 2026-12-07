import assert from 'node:assert/strict';
import {encode16} from '../formula.mjs';
function arithRows(){
 const pts=Array.from({length:16},(_,i)=>i),R=[],pairs=n=>n*(n-1)/2,tri=n=>n*(n-1)*(n-2)/6;
 function lex(n,a,b,c){return tri(n)-tri(n-a)+pairs(n-1-a)-pairs(n-b)+c-b}
 const O=(a,b,c)=>lex(16,a,b,c),U=(a,c,d)=>561+2*(lex(15,a,c-1,d-1)-1),V=(a,c,d)=>U(a,c,d)+1,M=(a,d)=>1471+455-tri(15-a)+pairs(14-a)-pairs(17-d),Z=(a,d,e)=>M(a,d)+e-d;
 for(const a of pts)for(const b of pts.filter(x=>x>a))for(const c of pts.filter(x=>x>b))for(const d of pts.filter(x=>x>c)){
  const x=O(a,b,c),y=O(a,b,d),z=O(a,c,d),w=O(b,c,d);
  for(const [i,j,k] of [[y,z,w],[x,z,w],[x,y,w],[x,y,z]]) R.push([-i,j,-k],[i,-j,k]);
  R.push([-x,-w,U(a,c,d)],[x,w,V(a,c,d)]);
 }
 for(const a of pts)for(const c of pts.filter(x=>a+2<=x))for(const d of pts.filter(x=>c<x)){
  R.push([-U(a,c,d),M(a,d)],[-V(a,c,d),-M(a,d)],[-U(a,c,d),O(a,c,d)],[-V(a,c,d),-O(a,c,d)]);
  for(const e of pts.filter(x=>d<x))R.push([-U(a,c,d),-O(c,d,e)],[-V(a,c,d),O(c,d,e),Z(a,d,e)]);
 }
 for(const a of pts)for(const d of pts.filter(x=>a+3<=x))for(const e of pts.filter(x=>d<x)){
  for(const b of pts.filter(x=>a<x&&x<e)) R.push([-Z(a,d,e),-O(a,b,e)]);
  for(const f of pts.filter(x=>e<x))R.push([-Z(a,d,e),O(d,e,f)]);
 }
 R.push([O(6,7,8)],[O(6,7,9)],[-O(6,8,9)],[-O(7,8,9)]);
 return R;
}

assert.deepEqual(arithRows(),encode16().clauses);
console.log('All 26849 numerical rows agree.');
