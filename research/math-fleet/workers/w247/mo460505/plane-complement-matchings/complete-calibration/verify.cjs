#!/usr/bin/env node
'use strict';
const single=require('../../automorphism-rigidity/single-prime-orbits/starters.json'),four=require('../../automorphism-rigidity/single-prime-orbits/four-axes/starters.json'),cyclic=require('../../point-transitive-cyclic-reduction/full-cyclic-systems/systems.json');
function calibrate(rows){
 const n=133,id=Array.from({length:n},(_,i)=>i),table=id.map(a=>id.map(b=>a===b?a:-1)),key=r=>r.slice().sort((a,b)=>a-b).join(',');
 if(rows.length!==2926)throw Error('expected full STS133');
 for(const r of rows){if(r.length!==3||new Set(r).size!==3)throw Error('line');for(const a of r)for(const b of r)if(a!==b){if(table[a][b]>=0)throw Error('double pair');table[a][b]=r.find(c=>c!==a&&c!==b)}}
 if(table.some(r=>r.includes(-1)))throw Error('missing');
 const cp=(p,q)=>q.map(j=>p[j]),pp=(p,k)=>{let f=id;while(k--)f=cp(p,f);return f;},mm=(w,u,v)=>cp(w,cp(u,cp(w,v))),permutes=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,1,0],[2,0,1]];
 const planes=new Set(), pencilHistogram={}, cleanOrders={}, exact10Components={},hProfiles={},lineFacts=[];
 for(const L of rows){
  const gens=L.map(a=>table[a]),visited=new Uint8Array(n);for(const a of L)visited[a]=1;
  const sizes=[];let planesAt=0;
  for(const x of id)if(!visited[x]){let Q=[x];visited[x]=1;for(let i=0;i<Q.length;i++)for(const g of gens){const h=g[Q[i]];if(!visited[h]){visited[h]=1;Q.push(h);}}
    sizes.push(Q.length);if(Q.length===10){const P=L.concat(Q),set=new Set(P);if(P.every(a=>P.every(b=>set.has(table[a][b])))){planes.add(key(P));planesAt++;}}
  }
  const sz=sizes.sort((a,b)=>a-b).join(',');pencilHistogram[sz]=(pencilHistogram[sz]||0)+1;exact10Components[planesAt]=(exact10Components[planesAt]||0)+1;
  let perfect=0,minMoved=130,maxMoved=0,totalMoved=0;
  for(const p of permutes){const [a,b,c]=p.map(i=>L[i]),[A,B,C]=p.map(i=>gens[i]),ab=cp(A,B),w1=pp(ab,5),w2=pp(mm(w1,cp(C,A),cp(A,C)),4),w3=pp(mm(w2,cp(B,A),ab),5);if(w3[a]!==b||w3[b]!==c||w3[c]!==a)throw Error('orientation');const outsideMoved=w3.filter((v,i)=>v!==i&&!L.includes(i)).length;if(!outsideMoved)perfect++;minMoved=Math.min(minMoved,outsideMoved);maxMoved=Math.max(maxMoved,outsideMoved);totalMoved+=outsideMoved;}
  cleanOrders[perfect]=(cleanOrders[perfect]||0)+1;
  lineFacts.push({planesAt,perfect,minMoved,maxMoved,totalMoved});
 }
 for(const P of planes){const ps=P.split(',').map(Number),U=id.filter(a=>!ps.includes(a)),seen=new Set(),cs=[];for(const x of U)if(!seen.has(x)){const a=[x];seen.add(x);for(let i=0;i<a.length;i++)for(const p of ps){const j=table[p][a[i]];if(!seen.has(j)){seen.add(j);a.push(j);}}cs.push(a.length);}const k=cs.sort((a,b)=>a-b).join(',');hProfiles[k]=(hProfiles[k]||0)+1;}
 return {lines:rows.length,planes:planes.size,planesPerLine:exact10Components,perfectOrdersPerLine:cleanOrders,leastExteriorDefects:Math.min(...lineFacts.map(f=>f.minMoved)),meanExteriorDefects:lineFacts.reduce((a,v)=>a+v.totalMoved,0)/(6*rows.length),pencilComponents:pencilHistogram,exteriorOrbits:hProfiles};
}
function tradeInventory(input,sym){
 const n=133,id=Array.from({length:n},(_,i)=>i),t=id.map(a=>Int16Array.from(id.map(b=>a===b?a:-1))),rows=input.map(r=>r.slice().sort((a,b)=>a-b)),k=r=>r.slice().sort((a,b)=>a-b).join(','),index=new Map(rows.map((r,j)=>[k(r),j]));
 function set(L){const[a,b,c]=L;t[a][b]=t[b][a]=c;t[a][c]=t[c][a]=b;t[b][c]=t[c][b]=a;}for(const l of rows)set(l);
 function planesAt(L){const seen=new Uint8Array(133),out=[];for(const a of L)seen[a]=1;for(let x=0;x<n;x++)if(!seen[x]){const Q=[x];seen[x]=1;for(let j=0;j<Q.length;j++)for(const p of L){const y=t[p][Q[j]];if(!seen[y]){seen[y]=1;Q.push(y);}}if(Q.length!==10)continue;const P=[...L,...Q].sort((a,b)=>a-b),S=new Set(P);if(P.every(a=>P.every(b=>S.has(t[a][b]))))out.push(P);}return out;}
 const planes=new Map();for(const l of rows)for(const p of planesAt(l))planes.set(k(p),p);const linePlanes=rows.map(()=>[]);for(const [z,p]of planes)for(let i=0;i<13;i++)for(let j=0;j<i;j++){const a=p[j],b=p[i],c=t[a][b];if(c>b)linePlanes[index.get(k([a,b,c]))].push(z);}
 const keyPas=function(P){return P.map(r=>index.get(k(r))).sort((a,b)=>a-b).join(',');};
 const byAnchor=id.map(()=>[]);for(const l of rows)for(const a of l)byAnchor[a].push(l.filter(x=>x!==a));
 let pasches=0,orbits=[],seenPas=new Set();
 for(const a of id)for(let i=0;i<byAnchor[a].length;i++)for(let j=0;j<i;j++){const [b,c]=byAnchor[a][i];for(let o=0;o<2;o++){const d=byAnchor[a][j][o],e=byAnchor[a][j][1-o],f=t[b][d];if(t[c][e]!==f)continue;const ps=[a,b,c,d,e,f];if(new Set(ps).size!==6||a!==Math.min(...ps))continue;pasches++;const old=[[a,b,c],[a,d,e],[f,b,d],[f,c,e]],ins=[[a,b,d],[a,c,e],[f,b,c],[f,d,e]],initial=keyPas(old);if(seenPas.has(initial))continue;
 let norb=0;for(let h=0;h<sym;h++){const shift=sym===133?(v=>(v+h)%133):(v=>7*(v/7|0)+(v+h)%7);const y=keyPas(old.map(rr=>rr.map(shift)));if(!seenPas.has(y)){seenPas.add(y);norb++;}}
 const hit=new Set(old.flatMap(r=>linePlanes[index.get(k(r))]));for(const q of ins)set(q);
 const news=new Map();for(const q of ins)for(const z of planesAt(q))if(!planes.has(k(z)))news.set(k(z),z);
 let lost=0;for(const z of hit){const p=planes.get(z),S=new Set(p);if(!p.every(u=>p.every(v=>S.has(t[u][v]))))lost++;}
 for(const q of old)set(q);orbits.push({points:ps,size:norb,added:news.size,lost,score:planes.size+news.size-lost});
 }}
 if(seenPas.size!==pasches||orbits.reduce((z,v)=>z+v.size,0)!==pasches)throw Error('Pasch census '+[seenPas.size,pasches]);
 const hist={};for(const v of orbits)hist[v.score]=(hist[v.score]||0)+v.size;
 return {planes:planes.size,pasches,orbits,scoreHistogram:hist};
}
const seven=rows=>rows.flatMap(r=>Array.from({length:7},(_,d)=>r.map(x=>7*(x/7|0)+(x+d)%7)));
const all=[['four axes',seven(four)],['one axis',seven(single)],...cyclic.flatMap((s,j)=>s.extensions.map((e,i)=>['C133 '+j+' '+i,s.commonGenerators.concat(e).flatMap(r=>Array.from({length:133},(_,h)=>r.map(x=>(x+h)%133)))]))];
const receipt=all.map(([name,rows],i)=>{const result=calibrate(rows),t=tradeInventory(rows,i<2?7:133);
 if(result.planes!==t.planes||result.perfectOrdersPerLine[0]!==2926||t.orbits.some(z=>z.added))throw Error('published baseline');
 return {name,...result,onePaschTrades:t.pasches,symmetryOrbitsOfTrades:t.orbits.length,postTradePlaneCounts:t.scoreHistogram};
});
console.log(JSON.stringify(receipt,null,2));
