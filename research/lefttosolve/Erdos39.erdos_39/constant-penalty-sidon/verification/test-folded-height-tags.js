function check(ok,m){if(!ok)throw Error(m);}
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function range(n){return Array.from({length:n},(_,i)=>i);}
function make(M){
 if(M===4)return [[0,2,5,7],[0,1,10,11],[0,4,8,12]];
 if(M===6)return [[0,1,14,15,28,29],[0,2,4,7,9,11],[0,6,12,18,24,30]];
 const h=M%2?(M+1)/2:M%4===0?M/2+1:M/2+2;
 check(h>0&&h+2<=M&&2*h>=M&&gcd(M,h)===1,'parameter');
 return [range(M).map(r=>h*r),range(M).map(r=>M*r),range(M).map(r=>r<h?r:M*h+r)];
}
const counts={moduli:0,successful_mixed_decodings:0,individual_tags:0,affine_grids:0,small_optima:[]};
for(let M=4;M<=320;M++){
 const W=make(M),R=2*M*(M-1)+1,seen=new Uint8Array(R);counts.moduli++;
 for(const A of W)for(const x of A){check(x>=0&&2*x<R,'range');counts.individual_tags++;}
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
   const marker=1+3*i+j;
   for(let u=0;u<M;u++)for(let v=0;v<M;v++){
     const key=W[i][u]+W[j][v];check(key<R&&seen[key]!==marker,'mixed collision');
     seen[key]=marker;counts.successful_mixed_decodings++;
   }
 }
}
for(let M=2;M<=100;M++) for(let a=1;a<=M+3;a++)for(let b=a+1;b<=M+3;b++)for(let c=b+1;c<=M+3;c++){
 const direct=(x,y)=>y/gcd(x,y)>=M;
 if(direct(a,b)&&direct(a,c)&&direct(b,c))check(c>=M+1,'affine lower bound');
 counts.affine_grids++;
}
function exactSmall(m,cap) {
 if(cap>30)throw Error("bitmask range");
 const classes=new Map(),S=[0];
 function rec(last,mask){
   if(S.length===m){ const old=classes.get(mask); if(!old||last<old.span)classes.set(mask,{mask,span:last,points:S.slice()});return; }
   for(let x=last+1;x<=cap-(m-S.length-1);x++){
     let z=mask;for(const p of S)z|=1<<(x-p-1);
     S.push(x);rec(x,z);S.pop();
   }
 }rec(0,0);
 const rows=[...classes.values()].sort((a,b)=>a.span-b.span||a.mask-b.mask);
 const edges=[];let comparisons=0,compatible=0;
 for(let j=0;j<rows.length;j++){
   const nei=[];
   for(let i=0;i<j;i++){ comparisons++;if((rows[i].mask&rows[j].mask)===0){nei.push(i);compatible++;}}
   for(let k=0;k<nei.length;k++)for(let h=0;h<k;h++){
      if((rows[nei[k]].mask&rows[nei[h]].mask)===0)return {m,diameter:rows[j].span,sets:[rows[nei[h]].points,rows[nei[k]].points,rows[j].points],distinct_masks:rows.length,prior_comparisons:comparisons,prior_disjoint_pairs:compatible,last_excluded:rows[j].span-1};
   }
 }return null;
}
for(const m of [2,3,4,5]){
 const v=exactSmall(m,m*m-1),expected=[0,0,3,8,12,20][m];
 check(v.diameter===expected,'unrestricted optimum');counts.small_optima.push(v);
}
console.log(JSON.stringify(counts));