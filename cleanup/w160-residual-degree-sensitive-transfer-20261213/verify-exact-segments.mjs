// W160 exact rational endpoint-region joining-point census, original inputs as in SPLIT-SEGMENTS.md.
// Run: node verify-grid-segments.mjs ResidualPairs.lean separate-deficits.json [witnesses.json]
// The new test is sufficient, not an exhaustive union-of-regions test.
import {readFileSync,writeFileSync} from 'node:fs';
function census(src,cert){
 const rows=src.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3).map(s=>s.match(/\d+/g).map(Number));
 const G=256,K=1000000,N=rows.length,ns=rows.map(r=>r[0]),B=Math.max(...ns);
 if(N!==524||cert.denominator!==K||cert.rows.length!==N||!Number.isSafeInteger(2*G*B**3))throw Error("shape/safe integer bound");
 const caps=rows.map(([n,...t])=>t.slice(0,16).map((x,k)=>x+t[k+16]));
 const C=[],active=Array.from({length:N},()=>[]);
 for(let i=0;i<N;i++){
  const [n,...t]=rows[i],r=cert.rows[i];
  if(Number(r.index)!==i||Number(r.n)!==n||n<=0||t.length!==32||t.some(x=>!Number.isSafeInteger(x)||x<0)||t.reduce((a,b)=>a+b,0)!==n||t.slice(0,16).reduce((a,b)=>a+b,0)*2!==n)throw Error("row "+i);
  for(const z of [...(r.left.usable?[0]:[]),...(r.right.usable?[1]:[]),2]){
   const q=z===0?Number(r.left.deficitUnits):z===1?Number(r.right.deficitUnits):Number(r.left.deficitUnits)+Number(r.right.deficitUnits);
   if(!Number.isSafeInteger(q)||q<0||q>K)throw Error("threshold");
   const tt=z===0?t.slice(0,16):z===1?t.slice(16):t,margins=[],id=C.length;
   for(let j=0;j<N;j++){
    let loss=0;for(let k=0;k<tt.length;k++)loss+=Math.max(0,tt[k]*ns[j]-caps[j][k%16]*n);
    const m=BigInt(q)*BigInt(n)*BigInt(ns[j])-BigInt(K)*BigInt(loss);margins.push(m);if(m>=0n)active[j].push(id);
   }
   C.push({i,z,n,q,tt,margins});
  }
 }
 function chord(j,k){
  let a=0n,b=1n,id=-1;
  for(const c of active[j]){let u=C[c].margins[j]*BigInt(ns[k]),v=C[c].margins[k]*BigInt(ns[j]);if(v>=0n)return [1n,1n,c];if(u*b>a*(u-v)){a=u;b=u-v;id=c}}
  return [a,b,id];
 }
 // Largest dyadic grid point in a convex region containing the start.
 // All intermediate Number products and sums are bounded by 2 G B^3 < 2^53.
 function grid(j,k){
  let best=0,id=-1;const m=ns[j],l=ns[k];
  for(const c of active[j]){
   const {n,q,tt}=C[c];
   if(C[c].margins[k]>=0n)return [G,c];
   const budget=Number(BigInt(q)*BigInt(n)*BigInt(m)*BigInt(l)*BigInt(G)/BigInt(K));
   if(!Number.isSafeInteger(budget))throw Error("budget");
   const A=tt.map((v,h)=>(v*m-caps[j][h%16]*n)*l),D=tt.map((v,h)=>(v*l-caps[k][h%16]*n)*m);
   function good(s){let loss=0;for(let h=0;h<A.length;h++)loss+=Math.max(0,(G-s)*A[h]+s*D[h]);return loss<=budget}
   if(best>0&&!good(best))continue;
   let lo=best,hi=G;
   while(hi-lo>1){const mid=(lo+hi)>>1;if(good(mid))lo=mid;else hi=mid}
   if(lo>best||id<0){best=lo;id=c}
  }
  return [best,id];
 }
 // Independent direct rational positive-part check (BigInt, not affine loss interpolation).
 function verify(id,j,k,s){
  if(id<0)return false;
  const {n,q,tt}=C[id],m=BigInt(ns[j]),l=BigInt(ns[k]),g=BigInt(G),a=BigInt(s),nn=BigInt(n);
  let loss=0n;for(let h=0;h<tt.length;h++){const cap=(g-a)*BigInt(caps[j][h%16])*l+a*BigInt(caps[k][h%16])*m;const diff=BigInt(tt[h])*m*l*g-cap*nn;loss+=diff>0n?diff:0n}
  return BigInt(K)*loss<=BigInt(q)*nn*m*l*g;
 }

 // Exact exit for an endpoint-active certificate by successively intersecting
 // the positive-part supporting affine inequalities. Every unsuccessful
 // iteration strictly decreases the rational endpoint; at most 2^32 sign
 // sets are possible (in fact only O(32) along the segment).
 function exitExact(c,j,k){
   const {n,q,tt}=C[c],m=ns[j],l=ns[k];
   const Kb=BigInt(K),budget=BigInt(q)*BigInt(n)*BigInt(m)*BigInt(l);
   const A=tt.map((v,h)=>Kb*BigInt((v*m-caps[j][h%16]*n)*l));
   const B=tt.map((v,h)=>Kb*BigInt((v*l-caps[k][h%16]*n)*m));
   let p=1n,d=1n;
   for(let iter=0;iter<=tt.length+2;iter++){
     let u=0n,v=0n;
     for(let h=0;h<A.length;h++)if(A[h]*(d-p)+B[h]*p>0n){u+=A[h];v+=B[h]}
     if(u*(d-p)+v*p<=budget*d)return [p,d,c];
     const np=budget-u,nd=v-u;
     if(np<0n||nd<=0n||np*d>=p*nd)throw Error("invalid cut");
     p=np;d=nd;
   }
   throw Error("too many cuts");
 }

 function exitBreakpoints(c,j,k){
   const {n,q,tt}=C[c],m=BigInt(ns[j]),l=BigInt(ns[k]),nn=BigInt(n),kb=BigInt(K);
   const A=tt.map((v,h)=>kb*(BigInt(v)*m-BigInt(caps[j][h%16])*nn)*l);
   const B=tt.map((v,h)=>kb*(BigInt(v)*l-BigInt(caps[k][h%16])*nn)*m);
   const budget=BigInt(q)*nn*m*l;
   const bp=[[0n,1n],[1n,1n]];
   for(let h=0;h<A.length;h++){if(A[h]*B[h]<0n){let x=A[h],y=A[h]-B[h];if(y<0n){x=-x;y=-y}bp.push([x,y]);}}
   bp.sort(([x,y],[p,d])=>x*d<p*y?-1:x*d>p*y?1:0);
   function val(p,d){let sum=0n;for(let h=0;h<A.length;h++){let z=A[h]*(d-p)+B[h]*p;if(z>0n)sum+=z}return sum;}
   let lp=0n,ld=1n;
   for(const [p,d] of bp){if(val(p,d)<=budget*d){lp=p;ld=d;continue}
     let mp=lp*d+p*ld,md=2n*ld*d,u=0n,v=0n;
     for(let h=0;h<A.length;h++)if(A[h]*(md-mp)+B[h]*mp>0n){u+=A[h];v+=B[h]}
     if(v<=u)throw Error("breakpoint slope");
     return [budget-u,v-u];
   }return [1n,1n];
 }

 function bestExact(j,k,gridBest){
   let p=BigInt(gridBest),d=BigInt(G),id=-1;
   for(const c of active[j]){
     if(!verify(c,j,k,gridBest))continue;
     const [a,b]=exitExact(c,j,k);const [x,y]=exitBreakpoints(c,j,k);if(a*y!==x*b)throw Error('independent exact root mismatch');
     if(a*d>p*b||id<0){p=a;d=b;id=c}
   }
   if(id<0)throw Error("no endpoint witness");
   return [p,d,id];
 }
 function verifyRational(id,j,k,p,d){
   const {n,q,tt}=C[id],m=BigInt(ns[j]),l=BigInt(ns[k]),nn=BigInt(n);
   let loss=0n;
   for(let h=0;h<tt.length;h++){
     const cap=(d-p)*BigInt(caps[j][h%16])*l+p*BigInt(caps[k][h%16])*m;
     const diff=BigInt(tt[h])*m*l*d-cap*nn;
     loss+=diff>0n?diff:0n;
   }
   return BigInt(K)*loss<=BigInt(q)*nn*m*l*d;
 }

 let common=0,chordSplit=0,gridExtra=0,exactExtra=0,nearMiss=0,uncovered=0;const witnesses=[],exactWitnesses=[];
 for(let j=0;j<N;j++)for(let k=j+1;k<N;k++){
  const [a,b]=chord(j,k);if(a===b){common++;continue}const [c,d]=chord(k,j);if(a*d+c*b>=b*d){chordSplit++;continue}
  const [s,i]=grid(j,k),[t,h]=grid(k,j);
  if(s+t>=G){if(!verify(i,j,k,s)||!verify(h,j,k,s))throw Error("join");gridExtra++;witnesses.push([j,k,C[i].i,C[i].z,C[h].i,C[h].z,s,G])}else if(s+t===G-1){nearMiss++;const [p,d,a]=bestExact(j,k,s),[q,e,b]=bestExact(k,j,t);if(p*e+q*d>=d*e){if(!verifyRational(a,j,k,p,d)||!verifyRational(b,j,k,p,d))throw Error('exact join');exactExtra++;exactWitnesses.push([j,k,C[a].i,C[a].z,C[b].i,C[b].z,p.toString(),d.toString()]);}else uncovered++;}else uncovered++;
 }
 if(common!==2347||chordSplit!==1100)throw Error("baseline");
 return {centers:N,certificates:C.length,grid:G,totalSegments:N*(N-1)/2,common,chordSplit,gridExtra,nearMiss,exactExtra,covered:common+chordSplit+gridExtra+exactExtra,uncovered,witnesses,exactWitnesses};
}
const {witnesses,exactWitnesses,...summary}=census(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')));
console.log(JSON.stringify(summary,null,2));
if(process.argv[4])writeFileSync(process.argv[4],JSON.stringify(exactWitnesses)+'\n');
