import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';

export function verifyFloorRecord(record,adj) {
 const {mask,numerator,denominator,tree}=record,sites=adj.map((_,i)=>i).filter(i=>mask>>i&1),n=sites.length;
 const chk=(ok,msg)=>{if(!ok)throw Error(msg);},int=x=>Number.isSafeInteger(x)&&x>=0,sum=a=>a.reduce((s,x)=>s+x,0n);
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 chk(Number.isInteger(mask)&&mask>0&&mask<65536&&int(numerator)&&int(denominator)&&denominator>0&&n*numerator<=denominator,'invalid simplex');
 const V=sites.map((_,i)=>sites.map((__,j)=>BigInt(numerator+(i===j?denominator-n*numerator:0))));
 const A=sites.map(i=>sites.map(j=>BigInt(adj[i]>>j&1))),stats={leaves:0,splits:0,terms:0,controls:0},best=[0n,1n];
 function visit(Q,node) {
   if(node.cut){const [i,j]=node.cut;chk(node.cut.length===2&&int(i)&&int(j)&&i!==j&&i<n&&j<n,'invalid bisection');
     const si=sum(Q[i]),sj=sum(Q[j]),v=Q[i].map((x,k)=>x*sj+Q[j][k]*si),g=v.reduce(gcd,0n),m=v.map(x=>x/g);
     const L=Q.slice(),R=Q.slice();L[i]=m;R[j]=m;stats.splits++;visit(L,node.left);visit(R,node.right);return;}
   chk(Array.isArray(node.terms)&&node.terms.length>0,'missing physical leaf');const S=Q.map(sum);let mass=0n;
   const tables=node.terms.map(t=>{chk(int(t.weight)&&t.weight>0&&t.Y.length===n,'bad policy mass');const w=BigInt(t.weight);mass+=w;
    const y=t.Y.map((v,i)=>{chk(v.length===n&&v.every(int),'bad integer table');const h=v.map(BigInt);chk(sum(h)===S[i]&&h.every((v,k)=>v<=2n*Q[i][k]),'infeasible physical endpoint');return h;});
    const D=y.map(x=>A.map(a=>sum(a.map((z,k)=>z*x[k]))));return {w,y,D};});
   const worst=[0n,1n];
   for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
     const q=tables.reduce((s,t)=>s+t.w*sum(t.y[i].map((x,k)=>x*t.D[j][k])),0n),d=8n*mass*S[i]*S[j];
     chk(50n*q<=d,'violated sparse-half control');if(q*worst[1]>worst[0]*d){worst[0]=q;worst[1]=d;}stats.controls++;
   }const g=gcd(...worst);worst[0]/=g;worst[1]/=g;chk(JSON.stringify(worst.map(String))===JSON.stringify(node.upper),'wrong leaf maximum');
   if(worst[0]*best[1]>best[0]*worst[1]){best[0]=worst[0];best[1]=worst[1];}stats.terms+=tables.length;stats.leaves++;
 }
 visit(V,tree);return {mask,sites:n,numerator,denominator,...stats,upper:best.map(String)};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
 const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
 const manifest=read('index.json'),adj=physicalAdj(),prior=read('../bispo-domains/bispo-domains.json');
 const seen=new Set(),representatives=new Set(),previous=prior.original_vega13_domains.concat(prior.bispo_domains.map(d=>d.mask));
 const ck=(ok,s)=>{if(!ok)throw Error(s);};
 for(let mask=0;mask<65536;mask++)ck(previous.some(d=>(mask&d)===mask)!==prior.remaining.includes(mask),'bad exhaustion');
 for(const group of manifest.groups){const target=group.rep,T=adj.map((_,j)=>j).filter(j=>target>>j&1);ck(!representatives.has(target),'duplicate representative');representatives.add(target);
   for(const {source,map} of group.maps){ck(!seen.has(source)&&prior.remaining.includes(source)&&map.length===16,'duplicate or unknown support');seen.add(source);
     const U=adj.map((_,j)=>j).filter(j=>source>>j&1),f=U.map(j=>parseInt(map[j],16));ck(U.length===T.length&&new Set(f).size===T.length&&f.every(i=>T.includes(i)),'nonbijective map');
     for(let a=0;a<U.length;a++)for(let b=0;b<U.length;b++)ck((adj[U[a]]>>U[b]&1)===(adj[f[a]]>>f[b]&1),'wrong graph isomorphism');
   }
 }
 ck(prior.remaining.length===seen.size&&manifest.groups.length===31,'incomplete physical support list');
 const checked=new Set();for(const r of manifest.receipts){const rec=read('records/'+r.mask+'-'+r.denominator+'.json');const result=verifyFloorRecord(rec,adj);
   ck(JSON.stringify(result)===JSON.stringify(r),'record mismatch');if(r.numerator===1&&r.denominator===r.sites+3)checked.add(r.mask);}
 ck(checked.size===representatives.size&&[...representatives].every(m=>checked.has(m)),'missing minimum-weight domain');
 console.log(JSON.stringify({originalSupports:65536,unrestrictedPrior:65536-seen.size,nearUniformResiduals:seen.size,representatives:representatives.size,verified:manifest.receipts},null,2));
}
