function published(){const base=[[0,2,13,37,51,52],[0,5,10,15,60,65],[0,6,12,32,39,40],[0,21,22,38,43,55],[0,25,34,41,54,57],[2,3,21,33,49,60],[6,9,22,41,52,60],[20,22,24,26,28,65],[20,25,30,35,60,61],[40,42,44,46,48,65],[40,45,50,55,60,62]];
 function image(g,x){if(x===65)return 65;if(x>=60)return 60+(x-60+g)%5;const y=x%20;return x-y+10*((Math.floor(y/10)+Math.floor(g/10))%2)+(y%10+g%10)%10;}
 const grp=Array.from({length:20},(_,g)=>Array.from({length:66},(_,x)=>image(g,x)));
 const blocks=new Map;for(const row of base)for(const h of grp){const b=row.map(x=>h[x]).sort((a,b)=>a-b);blocks.set(b.join(','),b);}
 return {blocks:[...blocks.values()],grp};}

function skeleton(B){
 const edges=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)edges.push(''+a+b);
 const edgeOf=[];for(const row of B){const vertices=row.filter(x=>x>=60);if(vertices.length!==2)continue;
 const tag=vertices.map(x=>x-60).sort((a,b)=>a-b).join(''),e=edges.indexOf(tag);
 for(const x of row.filter(p=>p<60)){if(edgeOf[x]!==undefined)throw Error('two edge blocks');edgeOf[x]=e;}}
 if(edgeOf.length!==60||new Set(edgeOf).size!==15)throw Error('edge fibres');
 const support=new Map(),fibres=Array.from({length:15},(_,e)=>edgeOf.flatMap((v,i)=>v===e?[i]:[]));
 for(const B0 of B){const fixed=B0.filter(x=>x>=60);if(fixed.length===2)continue;
 const e=B0.filter(x=>x<60).map(x=>edgeOf[x]).sort((a,b)=>a-b),f=fixed[0]??-1;
 if(new Set(e).size!==e.length)throw Error('repeated abstract edge');
 const key=f+'/'+e;if(!support.has(key))support.set(key,{edges:e,f,blocks:[]});support.get(key).blocks.push(B0);}
 const rows=[...support.values()],tags=new Set(rows.map(r=>r.f+'/'+r.edges)),central=new Set;
 if(rows.length!==32||rows.some(r=>r.blocks.length!==4))throw Error('wrong projection multiplicity');
 for(const [i,r] of rows.entries()){const deg=[0,0,0,0,0,0];for(const e of r.edges){deg[+edges[e][0]]++;deg[+edges[e][1]]++;}
 if(r.f>=0){if(deg[r.f-60]||deg.filter(x=>x===2).length!==5)throw Error('not a pentagon');}
 else{const a=deg.flatMap((v,i)=>v===3?[i]:[]);if(a.length!==3||deg.filter(v=>v===1).length!==3)throw Error('wrong triangle net');central.add(a.join(','));}}
 if(central.size!==20)throw Error('repeated central triangle');
 const perms=[];
 function permute(p,rest){if(rest.length){for(const i of rest)permute([...p,i],rest.filter(x=>x!==i));return;}
 const edge=edges.map(e=>edges.indexOf([p[+e[0]],p[+e[1]]].sort((a,b)=>a-b).join(''))),r=rows.map(w=>(w.f<0?-1:60+p[w.f-60])+'/'+w.edges.map(i=>edge[i]).sort((a,b)=>a-b));
 if(r.every(t=>tags.has(t)))perms.push({v:p,e:edge,r:r.map(t=>rows.findIndex(w=>w.f+'/'+w.edges===t))});}
 permute([],[0,1,2,3,4,5]);return{rows,edges,edgeOf,fibres,perms};
}

function binarySpace(s){
 const nrows=s.rows.length,V=s.rows.flatMap((r,i)=>r.edges.map(e=>[i,e])),g=Array.from({length:47},(_,i)=>i),find=i=>g[i]===i?i:g[i]=find(g[i]);let n=0;
 const cells=s.rows.map(()=>({}));for(const [r,e] of V){const a=find(r),b=find(nrows+e);if(a===b)cells[r][e]=1n<<BigInt(n++);else{cells[r][e]=0n;g[a]=b;}}
 const pairs=[];for(let i=0;i<15;i++)for(let j=0;j<i;j++){const ds=s.rows.flatMap((r,k)=>r.edges.includes(i)&&r.edges.includes(j)?[cells[k][i]^cells[k][j]]:[]);if(ds.length!==4)throw Error('wrong cross-edge multiplicity');pairs.push(ds);}
 const piv=new Map;for(const row of pairs){let h=row.reduce((u,v)=>u^v,0n);for(let i=n-1;i>=0;i--)if(h>>BigInt(i)&1n){if(piv.has(i))h^=piv.get(i);else{piv.set(i,h);break;}}}
 const re=[];let d=0;
 for(let i=0;i<n;i++){if(!piv.has(i)){re.push(1n<<BigInt(d++));continue;}let q=0n;for(let j=0;j<i;j++)if(piv.get(i)>>BigInt(j)&1n)q^=re[j];re.push(q);}
 const reduce=x=>re.reduce((u,v,i)=>x>>BigInt(i)&1n?u^v:u,0n);
 const forms=pairs.map(ds=>[reduce(ds[0]^ds[1]),reduce(ds[0]^ds[2])]);
 const coeff=cells.map(r=>Object.fromEntries(Object.entries(r).map(([e,v])=>[e,reduce(v)])));
 return {...s,V,n,d,rank:piv.size,coeff,forms};}

const model=binarySpace(skeleton(published().blocks));
if(model.perms.length!==120||model.n!==134||model.rank!==68||model.d!==66)throw Error('unexpected skeleton');
console.log(JSON.stringify({physicalBlocks:143,supports:model.rows.length,automorphisms:model.perms.length,freeIncidences:model.n,parityRank:model.rank,binaryDimension:model.d}));
export {published,skeleton,binarySpace};
