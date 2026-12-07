import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
function autos(p,adj){const n=p.sites.length,A=p.sites.map(i=>p.sites.map(j=>adj[i]>>j&1)),D=A.map(r=>r.reduce((a,b)=>a+b,0)),perm=Array(n).fill(-1),res=[];function go(mask,used){if(!mask){res.push(perm.slice());return}let best=-1,K=[];for(let i=0;i<n;i++)if(mask>>i&1){let z=[];for(let j=0;j<n;j++)if(!(used>>j&1)&&D[i]===D[j]&&perm.every((v,k)=>v<0||A[i][k]===A[j][v]))z.push(j);if(!z.length)return;if(best<0||z.length<K.length){best=i;K=z}}for(let j of K){perm[best]=j;go(mask^(1<<best),used|(1<<j));perm[best]=-1}}go((1<<n)-1,0);return res;}

export function verifyHardPricePacket(pack,poly,seed,adj,precomputed=null){
 const n=12,B=blocks(poly,adj),coords=poly.sites.map((_,i)=>i),all=(1<<n)-1,seen=new Set(),codes=new Set(seed.orbits),physical=new Set();
 const stats={representatives:0,physicalCones:0,leaves:0,splits:0,rays:0,controls:0,terms:0,largest:0},automorphisms=autos(poly,adj);
 function ck(v,s){if(!v)throw Error(s);}
 const total=v=>v.reduce((s,x)=>s+x,0),weight=(v,I)=>v.reduce((s,x,j)=>s+x*(I>>j&1),0);
 const independent=I=>Number.isInteger(I)&&I>0&&I<=all&&coords.every(i=>!(I>>i&1)||!(B.nb[i]&I));
 function half(v,p){
 const {I,J}=p,style=p.style||0;const y=v.map((x,k)=>2*x*(I>>k&1)),S=total(v);
 ck(independent(I)&&independent(J)&&!(I&J),'not disjoint independent sets');
 ck(['proper-color','independent-pair','greedy-pair'].includes(p.kind),'unknown selector');
 if(p.kind==='proper-color')ck(coords.every(k=>!((all^(I|J))>>k&1)||!(B.nb[k]&(all^(I|J)))),'third class is not independent');
 ck(Number.isInteger(style)&&style>=0&&style<=9,'unknown tie or price rule');
 const rank=j=>[weight(v,I&B.nb[j]),weight(v,B.nb[j]),j];
 const rules=[(c,d,i)=>[c,i],(c,d,i)=>[c,-i],(c,d,i)=>[c,d,i],(c,d,i)=>[c,-d,-i],(c,d,i)=>[4*c-d,c,i],(c,d,i)=>[4*c+d,c,-i],(c,d,i)=>[2*c-d,-d,i],(c,d,i)=>[2*c+d,d,i],(c,d,i)=>[c,(i*7+3)%n],(c,d,i)=>[8*c-d,c,-i]];
 const order=coords.filter(j=>J>>j&1).map(j=>({j,k:rules[style](...rank(j))})).sort((a,b)=>{for(let k=0;k<a.k.length;k++)if(a.k[k]!==b.k[k])return a.k[k]-b.k[k];return a.j-b.j;});
 let left=S-total(y);ck(left>=0,'first set too heavy');for(const {j} of order){const x=Math.min(left,2*v[j]);y[j]=x;left-=x;}
 if(p.kind!=='greedy-pair')ck(left===0,'second class does not fill half');
 while(left>0){const free=coords.filter(j=>y[j]<2*v[j]).sort((a,b)=>weight(y,B.nb[a])-weight(y,B.nb[b])||(style%2?b-a:a-b));ck(free.length>0,'no free coordinate');const j=free[0],x=Math.min(left,2*v[j]-y[j]);y[j]+=x;left-=x;}
 ck(total(y)===S&&y.every((x,k)=>Number.isSafeInteger(x)&&x>=0&&x<=2*v[k]),'endpoint outside actual capacities');return y;
 }
 for(const root of pack.cores){const id=4096*root.I+root.U;
 ck(codes.has(id)&&!seen.has(id),'incorrect or duplicate cone');seen.add(id);
 for(const g of automorphisms){const map=s=>g.reduce((z,v,i)=>z|((s>>i&1)<<v),0);physical.add(4096*map(root.I)+map(root.U));}
 const extra=B.owner(root.I).concat(B.choices(root.I,1,10).map(([v,r])=>v&root.U?r:r.map(x=>-x)),B.fail(root.I,root.U));
 function node(rec,more){if(rec.cut){ck(rec.cut.length===n&&rec.cut.every(Number.isSafeInteger)&&rec.cut.some(t=>t),'invalid subdivision');stats.splits++;node(rec.negative,more.concat([rec.cut.map(t=>-t)]));node(rec.positive,more.concat([rec.cut]));return;}
 const V=precomputed&&!more.length&&precomputed[id]?precomputed[id]:clipPoly(poly,B.base,extra.concat(more),5000).vertices;
 ck(V&&V.length===rec.n&&V.length>0,'wrong extreme rays');const S=V.map(total);
 for(const v of V){ck(v.every(x=>Number.isSafeInteger(x)&&x>=0)&&B.base.concat(extra,more).every(r=>v.reduce((s,h,j)=>s+h*r[j],0)>=0),'violated face row');}
 ck(rec.terms?.length>0,'no physical policies');let den=0n;
 const terms=rec.terms.map(p=>{const a=BigInt(p.weight);ck(a>0n,'nonpositive coefficient');den+=a;const Y=V.map(v=>half(v,p)),D=Y.map(y=>B.nb.map(m=>weight(y,m)));return {a,f:Number(a),Y,D};});
 const imax=Math.max(...S),small=den*BigInt(imax)**2n*25n<9007199254740991n;
 for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){let zz=0,Z=0n;for(const t of terms){let z=0;for(let k=0;k<n;k++)z+=t.Y[i][k]*t.D[j][k];ck(Number.isSafeInteger(z),'physical cost outside exact integers');if(small)zz+=t.f*z;else Z+=t.a*BigInt(z);}
 if(small)ck(25*zz<=4*Number(den)*S[i]*S[j],'incorrect mixed half');else ck(25n*Z<=4n*den*BigInt(S[i])*BigInt(S[j]),'incorrect big-integer mixed half');
 stats.controls++;}stats.terms+=terms.length;stats.leaves++;stats.rays+=V.length;stats.largest=Math.max(stats.largest,V.length);}
 node(root,[]);
 }
 stats.representatives=seen.size;stats.physicalCones=physical.size;return stats;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const key=process.argv[2]||'first',read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
 const seed=read('../capacity-price-cones/24542-price-forest.json'),adj=physicalAdj(),poly=weightPoly(adj,24542);verifySeedForest(seed,adj);
 const report=verifyHardPricePacket(read('price-cones-'+key+'.json'),poly,seed,adj);
 if(JSON.stringify(report)!==JSON.stringify(read('price-cones-'+key+'-replay.json')))throw Error('receipt mismatch');
 console.log(JSON.stringify(report,null,2));
}
