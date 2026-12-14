import {readFileSync} from 'node:fs';
function audit(pair,graph,old,packets){
 const ck=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((s,x)=>s+x,0n);
 const rows=pair.split("\n").flatMap(line=>{const m=line.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);return m?[{n:BigInt(m[1]),p:m[2].split(",").map((x,i)=>BigInt(x)+BigInt(m[3].split(",")[i]))}]:[]});
 ck(rows.length===524&&rows.every(r=>r.p.length===16&&sum(r.p)===r.n),"rows");
 const keys=new Set(old.witnesses.map(t=>t.ids.join(",")));ck(keys.size===399,"old count");
 const targets=new Set(old.undecided.map(ids=>ids.join(",")));ck(targets.size===405&&[...targets].every(k=>!keys.has(k)),"disjoint targets");
 const det=A=>{const n=A.length,B=A.map(r=>r.slice());let d=1n,sign=1n;for(let k=0;k<n-1;k++){let p=k;while(p<n&&!B[p][k])p++;if(p===n)return 0n;if(p!==k){[B[p],B[k]]=[B[k],B[p]];sign=-sign}const x=B[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){const u=x*B[i][j]-B[i][k]*B[k][j];ck(u%d===0n,"Bareiss divisibility");B[i][j]=u/d}for(let i=k+1;i<n;i++)B[i][k]=0n;d=x}return sign*B[n-1][n-1]};
 const mat=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges){ck(i!==j&&mat[i][j]===0n,"edge duplication");mat[i][j]=mat[j][i]=1n}
 let leaves=0,internal=0,vertices=0,faces=0,stationary=0,weighted=0,whole=0,maxDepth=0,seen=0,ranked=0,exact=0;
 function inspect(t,V,d,rr){maxDepth=Math.max(maxDepth,d);if(Array.isArray(t)){ck(t.length===4&&d<2,"partition");internal++;let [a,b,c]=V,ab=a.map((x,i)=>x+b[i]),ac=a.map((x,i)=>x+c[i]),bc=b.map((x,i)=>x+c[i]),tw=x=>x.map(v=>2n*v);const regions=[[tw(a),ab,ac],[ab,tw(b),bc],[ac,bc,tw(c)],[ab,bc,ac]];t.forEach((ch,j)=>inspect(ch,regions[j],d+1,rr));return}
 ck(t&&Number.isInteger(t.mask)&&t.mask>=0&&t.mask<65536&&Number.isInteger(t.pivot)&&t.pivot>=0&&t.pivot<16&&!(t.mask&(1<<t.pivot)),"selector");ck(t.mode.length===2&&t.mode.every(x=>Number.isSafeInteger(x)&&x>=0)&&t.mode.some(x=>x>0),"weights");if(t.mode.every(x=>x>0))weighted++;
 const B=2n*rr.reduce((s,r)=>s*r.n,1n),D=B*2n**BigInt(d);
 const C=V.map(v=>Array.from({length:16},(_,i)=>sum(v.map((w,j)=>w*rr[j].p[i]*(B/rr[j].n)))));
 const H=C.map(c=>{const h=c.map((x,i)=>t.mask&(1<<i)?x:0n);h[t.pivot]=D/2n-sum(h);ck(sum(c)===D&&sum(h)*2n===D&&h.every((x,i)=>0n<=x&&x<=c[i]),"mass/capacity");vertices++;return h});
 const O=C.map((c,j)=>c.map((x,i)=>x-H[j][i]));
 const bil=(a,b)=>sum(a.map((x,i)=>x*sum(b.map((y,j)=>mat[i][j]*y))));
 const M=H.map((h,i)=>H.map((g,j)=>BigInt(t.mode[0])*(D*D-25n*bil(h,g))+BigInt(t.mode[1])*(D*D-25n*bil(O[i],O[j]))));
 for(let s=1;s<8;s++){const I=[0,1,2].filter(i=>s&(1<<i)),A=I.map(i=>[...I.map(j=>M[i][j]),-1n]);A.push([...I.map(()=>1n),0n]);const z=det(A);faces++;if(z===0n)continue;const ns=A[0].map((_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(ns.slice(0,-1).every(x=>x*z>0n)){stationary++;ck(ns.at(-1)*z>=0n,"negative stationary face")}}
 leaves++;
 }
 for(const b of packets){ck(b.start===seen&&b.end-b.start===b.result.length&&b.complete===b.result.length,"batch");ranked+=b.ranked;exact+=b.exact;for(const t of b.result){ck(t.complete&&t.ids.join(",")===old.undecided[seen].join(",")&&targets.delete(t.ids.join(",")),"unexpected or missing parent");if(!Array.isArray(t.tree))whole++;inspect(t.tree,[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],0,t.ids.map(i=>rows[i]));seen++}}
 ck(seen===405&&targets.size===0&&leaves===405+3*internal,"coverage");
 return {parents:seen,priorObstructionParents:keys.size,combinedParents:seen+keys.size,whole,leaves,internal,vertices,faces,stationary,weighted,maxDepth,ranked,exact};
}
const [p,g,o,...w]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(audit(p,JSON.parse(g),JSON.parse(o),w.map(JSON.parse)),null,2));
