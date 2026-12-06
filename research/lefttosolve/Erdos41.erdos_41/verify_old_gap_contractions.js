'use strict';
// Test integer old-gap trajectories, denominators and their terminal preimage bound.
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return Math.abs(a);}
function normalized(p,c,q){const g=gcd(gcd(p,c),q);return [p/g,c/g,q/g];}
function compose(after,before){
 const [p,c,q]=after,[a,b,v]=before;
 return normalized(p*a,p*b+c*v,q*v);
}
function apply(f,x){const [p,c,q]=f,n=p*x+c;return n%q===0?n/q:null;}
function b3(A){
 const S=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
   const s=A[i]+A[j]+A[k];if(S.has(s))return false;S.add(s);
 }return true;
}
const stats={rows:0,tests:0,internalStarts:0,shortPaths:0,witnessedLongPaths:0};
function test(A,H,palette,K){
 const D=new Set(),inside=new Set();
 for(let j=0;j<A.length;j++)for(let i=0;i<j;i++){
   const d=A[j]-A[i];D.add(d);if(A[j]<=H)inside.add(d);
 }
 let layer=[[1,0,1]];const shorter=new Map();
 for(let k=0;k<K;k++){
   const next=new Map();for(const w of layer){
     shorter.set(w.join(','),w);
     for(const f of palette){const v=compose(f,w);next.set(v.join(','),v);}
   }
   layer=[...next.values()];
 }
 let long=0,short=0;const terminals=new Map();
 for(const d of inside){
   let paths=[d];for(let i=0;i<K;i++)
     paths=[...new Set(paths.flatMap(x=>palette.map(f=>apply(f,x))).filter(x=>D.has(x)))];
   if(paths.length){
     long++;
     if(!layer.some(w=>paths.includes(apply(w,d))))throw Error('missing integer composite');
   }else{
     short++;let x=d,depth=0;
     while(true){const y=palette.map(f=>apply(f,x)).find(z=>D.has(z));
       if(y===undefined)break;if(++depth>=K)throw Error('short path overflow');x=y;
     }
     terminals.set(x,(terminals.get(x)||0)+1);
   }
 }
 for(const count of terminals.values())if(count>shorter.size)throw Error('terminal preimage budget');
 let integerBudget=0;
 for(const w of layer){
   const slopeDen=w[2]/gcd(w[0],w[2]);
   const accepted=[...inside].filter(d=>apply(w,d)!==null);
   if(accepted.length && accepted.some(d=>(d-accepted[0])%slopeDen!==0))throw Error('residue disjointness');
   integerBudget+=accepted.length;
 }
 if(long>integerBudget || short>terminals.size*shorter.size)throw Error('global charge');
 stats.tests++;stats.internalStarts+=inside.size;stats.shortPaths+=short;stats.witnessedLongPaths+=long;
}
function visit(A){
 ++stats.rows;
 for(const H of [12,10000])for(const P of [
   [[1,0,2],[2,0,3]],[[1,1,3],[1,3,5]],[[1,-2,4],[1,1,5]],[[3,0,2]]
 ])test(A,H,P,3);
 if(A.length===5)return;
 for(let n=A[A.length-1]+1;n<=19;n++){const row=[...A,n];if(b3(row))visit(row);}
}
visit([0]);
const big=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
for(const P of [[[1,0,2],[2,0,3]],[[2,1,3],[3,-2,5]],[[3,0,2]]])test(big,7826,P,5);
const geometric=Array.from({length:9},(_,i)=>4**i);
if(!b3(geometric))throw Error('geometric witness');
test(geometric,4**8,[[1,0,4],[1,0,16]],4);
test(geometric,4**8,[[4,0,1]],4);
if(!stats.witnessedLongPaths)throw Error('long paths not exercised');
console.log(JSON.stringify(stats));

// Receipt: {"rows":458,"tests":3669,"internalStarts":12938,"shortPaths":12918,"witnessedLongPaths":20}
