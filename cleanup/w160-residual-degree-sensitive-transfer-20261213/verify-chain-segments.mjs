// Exact arbitrary convex-region chain search; candidate selection is limited to the specified grid-sum band.
import {readFileSync,writeFileSync} from 'node:fs';
function chains(src,cert,minGrid=224){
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
   for(let j=0;j<N;j++){let loss=0;for(let h=0;h<tt.length;h++)loss+=Math.max(0,tt[h]*ns[j]-caps[j][h%16]*n);
    const m=BigInt(q)*BigInt(n)*BigInt(ns[j])-BigInt(K)*BigInt(loss);margins.push(m);if(m>=0n)active[j].push(id);}
   C.push({i,z,n,q,tt,margins});
  }
 }
 function chord(j,k){let a=0n,b=1n;for(const id of active[j]){const c=C[id],u=c.margins[j]*BigInt(ns[k]),v=c.margins[k]*BigInt(ns[j]);if(v>=0n)return [1n,1n];if(u*b>a*(u-v)){a=u;b=u-v}}return [a,b]}
 function grid(j,k){let best=0;const m=ns[j],l=ns[k];for(const id of active[j]){const {n,q,tt,margins}=C[id];if(margins[k]>=0n)return G;
   const budget=Number(BigInt(q)*BigInt(n)*BigInt(m)*BigInt(l)*BigInt(G)/BigInt(K));
   const A=tt.map((v,h)=>(v*m-caps[j][h%16]*n)*l),D=tt.map((v,h)=>(v*l-caps[k][h%16]*n)*m);
   function good(s){let loss=0;for(let h=0;h<A.length;h++)loss+=Math.max(0,(G-s)*A[h]+s*D[h]);return loss<=budget}
   if(best>0&&!good(best))continue;let lo=best,hi=G;while(hi-lo>1){const mid=(lo+hi)>>1;if(good(mid))lo=mid;else hi=mid}best=Math.max(lo,best);
  }return best}
 function direct(id,j,k,p,d){const {n,q,tt}=C[id],m=BigInt(ns[j]),l=BigInt(ns[k]),nn=BigInt(n);let loss=0n;for(let h=0;h<tt.length;h++){const cap=(d-p)*BigInt(caps[j][h%16])*l+p*BigInt(caps[k][h%16])*m;const diff=BigInt(tt[h])*m*l*d-cap*nn;if(diff>0n)loss+=diff}return BigInt(K)*loss<=BigInt(q)*nn*m*l*d}
 function exit(id,j,k,lp,ld){
  const {n,q,tt}=C[id],m=BigInt(ns[j]),l=BigInt(ns[k]),nn=BigInt(n),kb=BigInt(K),Q=BigInt(q)*nn*m*l;
  const A=tt.map((v,h)=>kb*(BigInt(v)*m-BigInt(caps[j][h%16])*nn)*l);
  const B=tt.map((v,h)=>kb*(BigInt(v)*l-BigInt(caps[k][h%16])*nn)*m);
  let p=1n,d=1n;
  for(let iter=0;iter<=tt.length+2;iter++){
   let u=0n,v=0n;for(let h=0;h<A.length;h++)if(A[h]*(d-p)+B[h]*p>0n){u+=A[h];v+=B[h]}
   if(u*(d-p)+v*p<=Q*d)return [p,d];
   const np=Q-u,nd=v-u;
   if(nd<=0n||np*d>=p*nd||np*ld<lp*nd)throw Error("cut");p=np;d=nd;
  }throw Error("too many cuts")
 }
 function best(j,k,ids,p,d){let bp=p,bd=d,bi=-1;for(const id of ids){if(!direct(id,j,k,p,d))continue;const [x,y]=exit(id,j,k,p,d);if(x*bd>bp*y){bp=x;bd=y;bi=id}}return [bp,bd,bi]}
 // Necessary lower bound for a region at a rational parameter: use coordinatewise
 // maximum capacity over the containing grid cell. All Number arithmetic is exact.
 function candidates(j,k,p,d){
  const m=ns[j],l=ns[k],s=Number(p*BigInt(G)/d),t=Math.min(G,s+1);
  const upper=caps[j].map((v,h)=>Math.max((G-s)*v*l+s*caps[k][h]*m,(G-t)*v*l+t*caps[k][h]*m));
  const out=[];
  for(let id=0;id<C.length;id++){const {n,q,tt}=C[id];const budget=Number(BigInt(q)*BigInt(n)*BigInt(m)*BigInt(l)*BigInt(G)/BigInt(K));let loss=0;
   for(let h=0;h<tt.length&&loss<=budget;h++)loss+=Math.max(0,G*tt[h]*m*l-upper[h%16]*n);
   if(loss<=budget)out.push(id);
  }return out
 }
 let common=0,chordOnly=0,gridOnly=0,exactOnly=0,selected=0,failed=0;const witnesses=[],stalls=[];
 for(let j=0;j<N;j++)for(let k=j+1;k<N;k++){
  const [a,b]=chord(j,k);if(a===b){common++;continue}const [c,d]=chord(k,j);if(a*d+c*b>=b*d){chordOnly++;continue}
  const s=grid(j,k),t=grid(k,j);if(s+t>=G){gridOnly++;continue}if(s+t<minGrid)continue;
  const [p,e,first]=best(j,k,active[j],0n,1n),[q,f]=best(k,j,active[k],0n,1n);
  if(p*f+q*e>=e*f){exactOnly++;continue}
  selected++;
  let x=p,y=e;const chain=[];
  if(first>=0)chain.push([first,"0","1",x.toString(),y.toString()]);
  for(let step=0;step<=C.length;step++){
    const ids=candidates(j,k,x,y),[u,v,id]=best(j,k,ids,x,y);
    if(id<0){failed++;stalls.push([j,k,s+t,x.toString(),y.toString()]);break}
    if(!direct(id,j,k,x,y)||!direct(id,j,k,u,v)||u*y<=x*v)throw Error("bad chain");
    chain.push([id,x.toString(),y.toString(),u.toString(),v.toString()]);x=u;y=v;
    if(x===y){witnesses.push({j,k,gridSum:s+t,chain:chain.map(([id,...rs])=>[C[id].i,C[id].z,...rs])});break}
    if(step===C.length)throw Error("nontermination")
  }
 }
 if(common!==2347||chordOnly!==1100||gridOnly!==1843||exactOnly!==15||selected!==failed+witnesses.length)throw Error("baseline mismatch");
 return {minGrid,centers:N,certificates:C.length,totalSegments:N*(N-1)/2,common,chordOnly,gridOnly,exactOnly,selected,failed,additional:witnesses.length,covered:common+chordOnly+gridOnly+exactOnly+witnesses.length,witnesses,stalls}
}
const {witnesses,stalls,...summary}=chains(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')),Number(process.argv[4]||224));
console.log(JSON.stringify(summary,null,2));
if(process.argv[5])writeFileSync(process.argv[5],JSON.stringify({witnesses,stalls})+'\n');
