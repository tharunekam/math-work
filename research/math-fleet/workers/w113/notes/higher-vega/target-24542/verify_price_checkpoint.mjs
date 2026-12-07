import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {negativePartPSD} from '../minimal-capacity-triangles/quadratic_minorant.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
function autos(p,adj){const n=p.sites.length,A=p.sites.map(i=>p.sites.map(j=>adj[i]>>j&1)),D=A.map(r=>r.reduce((a,b)=>a+b,0)),perm=Array(n).fill(-1),res=[];function go(mask,used){if(!mask){res.push(perm.slice());return}let best=-1,K=[];for(let i=0;i<n;i++)if(mask>>i&1){let z=[];for(let j=0;j<n;j++)if(!(used>>j&1)&&D[i]===D[j]&&perm.every((v,k)=>v<0||A[i][k]===A[j][v]))z.push(j);if(!z.length)return;if(best<0||z.length<K.length){best=i;K=z}}for(let j of K){perm[best]=j;go(mask^(1<<best),used|(1<<j));perm[best]=-1}}go((1<<n)-1,0);return res;}

export function verifyHardPricePacket(pack,poly,seed,adj,precomputed=null){
 const n=poly.sites.length,space=2**n;
 if(n>16||pack.mask!==seed.target||poly.sites.join(',')!==seed.sites.join(','))throw Error('incorrect physical support');
 const B=blocks(poly,adj),coords=poly.sites.map((_,i)=>i),all=(1<<n)-1,seen=new Set(),codes=new Set(seed.orbits),physical=new Set();
 const stats={representatives:0,physicalCones:0,leaves:0,splits:0,rays:0,controls:0,terms:0,largest:0,pulls:0,pyramids:0},automorphisms=autos(poly,adj);
 function ck(v,s){if(!v)throw Error(s);}
 const total=v=>v.reduce((s,x)=>s+x,0),weight=(v,I)=>v.reduce((s,x,j)=>s+x*(I>>j&1),0);
 const independent=I=>Number.isInteger(I)&&I>0&&I<=all&&coords.every(i=>!(I>>i&1)||!(B.nb[i]&I));
 function half(v,p,ray){
 if(p.kind==="physical"){const code=p.endpoint[ray],mask=Math.floor(code/(n+1)),part=code%(n+1);ck(Number.isSafeInteger(code)&&code>=0&&mask<space&&!(mask>>part&1),"invalid boxed endpoint encoding");const y=v.map((x,k)=>2*x*(mask>>k&1)),S=total(v);if(part<n)y[part]=S-total(y);ck(total(y)===S&&y.every((x,k)=>Number.isSafeInteger(x)&&x>=0&&x<=2*v[k]),"box or half mass");return y;}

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
 for(const root of pack.cores){const id=space*root.I+root.U;
 ck(codes.has(id)&&!seen.has(id),'incorrect or duplicate cone');seen.add(id);
 for(const g of automorphisms){const map=s=>g.reduce((z,v,i)=>z|((s>>i&1)<<v),0);physical.add(space*map(root.I)+map(root.U));}
 const extra=B.owner(root.I).concat(B.choices(root.I,1,10).map(([v,r])=>v&root.U?r:r.map(x=>-x)),B.fail(root.I,root.U));
 function node(rec,more,context=null){if(rec.cut){ck(!context&&rec.cut.length===n&&rec.cut.every(Number.isSafeInteger)&&rec.cut.some(t=>t),'invalid subdivision');stats.splits++;node(rec.negative,more.concat([rec.cut.map(t=>-t)]));node(rec.positive,more.concat([rec.cut]));return;}
 const allV=context?context.allV:(precomputed&&!more.length&&precomputed[id]?precomputed[id]:clipPoly(poly,B.base,extra.concat(more),5000).vertices);
 ck(allV?.length>0,'no exact root rays');const face=context?context.face:allV.map((_,i)=>i),anchor=context?context.anchor:[];
 if(Number.isInteger(rec.pull)){
 ck(!context?.synthetic&&face.includes(rec.pull)&&Array.isArray(rec.children),'unavailable apex or unverified synthetic facets');
 const defining=B.base.concat(extra,more),sets=[],lookup=new Set();
 for(const [index,r] of defining.entries()){const z=face.filter(j=>allV[j].reduce((s,x,k)=>s+x*r[k],0)===0);if(!z.length||z.length===face.length)continue;const key=z.join(',');if(lookup.has(key))continue;lookup.add(key);sets.push({index,z,has:new Set(z)});}
 const facets=sets.filter(x=>!x.has.has(rec.pull)&&!sets.some(y=>x!==y&&x.z.length<y.z.length&&x.z.every(j=>y.has.has(j))));
 ck(facets.length>0&&rec.children.length===facets.length&&new Set(rec.children.map(c=>c.row)).size===facets.length,'missing or duplicate opposite facet');
 stats.pulls++;stats.pyramids+=facets.length;for(const f of facets){const c=rec.children.find(v=>v.row===f.index);ck(c?.tree,'missing geometric opposite facet');node(c.tree,more,{allV,face:f.z,anchor:anchor.concat(rec.pull)});}return;
 }
 const V=anchor.concat(face).map(j=>allV[j]);
 if(rec.pending){ck(pack.allowPending===true&&V.length===rec.n&&!rec.terms,'invalid pending face');stats.pending=(stats.pending||0)+1;return;}
 if(rec.bisect){const [i,j]=rec.bisect;ck(rec.bisect.length===2&&i!==j&&Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&j>=0&&i<V.length&&j<V.length,'invalid edge subdivision');
 const a=V[i].map(BigInt),b=V[j].map(BigInt),A=a.reduce((s,x)=>s+x),B=b.reduce((s,x)=>s+x),c=a.map((t,k)=>t*B+b[k]*A),gcd=(a,b)=>b?gcd(b,a%b):a,g=c.reduce(gcd,0n),m=c.map(v=>Number(v/g));ck(m.every((x,k)=>Number.isSafeInteger(x)&&BigInt(x)*g===c[k]),'physical midpoint overflow');
 const L=V.slice(),R=V.slice(),sub=V.map((_,k)=>k);L[i]=m;R[j]=m;stats.edgeBisections=(stats.edgeBisections||0)+1;node(rec.left,more,{allV:L,face:sub,anchor:[],synthetic:true});node(rec.right,more,{allV:R,face:sub,anchor:[],synthetic:true});return;}
 ck(V&&V.length===rec.n&&V.length>0,'wrong extreme rays');const S=V.map(total);
 for(const v of V){ck(v.every(x=>Number.isSafeInteger(x)&&x>=0)&&B.base.concat(extra,more).every(r=>v.reduce((s,h,j)=>s+h*r[j],0)>=0),'violated face row');}
 ck(rec.terms?.length>0,'no physical policies');let den=0n;
 const terms=rec.terms.map(p=>{const a=BigInt(p.weight);ck(a>0n,'nonpositive coefficient');den+=a;if(p.kind==="physical")ck(p.endpoint.length===V.length,"partial endpoint table");const Y=V.map((v,i)=>half(v,p,i)),D=Y.map(y=>B.nb.map(m=>weight(y,m)));return {a,f:Number(a),Y,D};});
 const imax=Math.max(...S),small=den*BigInt(imax)**2n*25n<9007199254740991n;
 const dd=rec.method==='diagonal-dominance',psd=rec.method==='psd-minorant',schur=rec.method==='nonnegative-schur',matrix=(psd||schur)?V.map(()=>V.map(()=>0n)):null,gcd=(a,b)=>b?gcd(b,a%b):a;
 const lcm=dd?S.reduce((s,x)=>s*BigInt(x)/gcd(s,BigInt(x)),1n):1n,fac=dd?S.map((x,i)=>lcm*BigInt(rec.scaling?rec.scaling[i]:1)/BigInt(x)):[],slack=dd?S.map(()=>0n):[];let negative=0;if(rec.scaling)ck(dd&&rec.scaling.length===S.length&&rec.scaling.every(u=>Number.isSafeInteger(u)&&u>0),'invalid diagonal scaling');
 for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){let zz=0,Z=0n;for(const t of terms){let z=0;for(let k=0;k<n;k++)z+=t.Y[i][k]*t.D[j][k];ck(Number.isSafeInteger(z),'physical cost outside exact integers');if(small)zz+=t.f*z;else Z+=t.a*BigInt(z);}
 if(dd||psd||schur){const B=small?BigInt(4*Number(den)*S[i]*S[j]-25*zz):4n*den*BigInt(S[i])*BigInt(S[j])-25n*Z;
 if(psd||schur)matrix[i][j]=matrix[j][i]=B;else if(i===j)slack[i]+=B*fac[i];else if(B<0n){slack[i]+=B*fac[j];slack[j]+=B*fac[i];negative++;}}
 else if(small)ck(25*zz<=4*Number(den)*S[i]*S[j],'incorrect mixed half');else ck(25n*Z<=4n*den*BigInt(S[i])*BigInt(S[j]),'incorrect big-integer mixed half');
 stats.controls++;}
 if(schur){
   const size=V.length,scale=10000000000n,alive=Array(size).fill(true),floor=(a,b)=>a<0n?-((-a+b-1n)/b):a/b;let bad=0;
   for(let i=0;i<size;i++)for(let j=0;j<=i;j++){if(i!==j&&matrix[i][j]<0n)bad++;const x=floor(scale*matrix[i][j],4n*den*BigInt(S[i])*BigInt(S[j]));matrix[i][j]=matrix[j][i]=x;}
   ck(Array.isArray(rec.pivots)&&rec.pivots.length<=size&&bad===rec.negative_pairs,'wrong Schur metadata');
   for(const i of rec.pivots){ck(Number.isSafeInteger(i)&&i>=0&&i<size&&alive[i]&&matrix[i][i]>=0n,'invalid Schur pivot');const d=matrix[i][i],J=[];
     for(let j=0;j<size;j++)if(i!==j&&alive[j]&&matrix[i][j]<0n)J.push(j);
     ck(!J.length||d>0n,'zero pivot with negative neighbor');
     for(let a=0;a<J.length;a++)for(let b=0;b<=a;b++){const j=J[a],k=J[b],v=matrix[j][k]+floor(-matrix[i][j]*matrix[i][k],d);matrix[j][k]=matrix[k][j]=v;}
     alive[i]=false;}
   for(let i=0;i<size;i++)if(alive[i])for(let j=0;j<=i;j++)if(alive[j])ck(matrix[i][j]>=0n,'negative residual after square completion');
   stats.schurLeaves=(stats.schurLeaves||0)+1;stats.schurPivots=(stats.schurPivots||0)+rec.pivots.length;
 }
 if(psd){ck(negativePartPSD(matrix),'non-PSD gap minorant');stats.psdLeaves=(stats.psdLeaves||0)+1;}
 if(dd){ck(negative===rec.negative_pairs&&slack.every(v=>v>=0n),'diagonal surplus or negative-pair count');stats.diagonalLeaves=(stats.diagonalLeaves||0)+1;stats.negativePairs=(stats.negativePairs||0)+negative;}
 stats.terms+=terms.length;stats.leaves++;stats.rays+=V.length;stats.largest=Math.max(stats.largest,V.length);}
 node(root,[]);
 }
 stats.representatives=seen.size;stats.physicalCones=physical.size;return stats;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const [index,allow]=process.argv.slice(2);const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
 const seed=read('../capacity-price-cones/24542-price-forest.json'),adj=physicalAdj(),poly=weightPoly(adj,24542);verifySeedForest(seed,adj);
 const tree=read('checkpoints/root-'+Number(index)+'.json');if(tree.index!==Number(index))throw Error('wrong root');
 const report=verifyHardPricePacket({mask:24542,allowPending:allow==='--allow-pending',cores:[tree]},poly,seed,adj);console.log(JSON.stringify(report,null,2));
}
