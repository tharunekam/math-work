import assert from 'node:assert/strict';

function pentagonChoices(){
 const S=[0,1,2,3,4,5],perm=a=>a.length?a.flatMap(k=>perm(a.filter(x=>x!==k)).map(t=>[k,...t])):[[]],edge=(a,b)=>6*Math.min(a,b)+Math.max(a,b);
 const C=S.map(v=>{const K=S.filter(x=>x!==v),E=K.flatMap((x,i)=>K.slice(i+1).map(y=>edge(x,y))),t=new Map;for(const tail of perm(K.slice(1))){const q=[K[0],...tail],A=q.map((x,i)=>edge(x,q[(i+1)%5])).sort((x,y)=>x-y),B=E.filter(x=>!A.includes(x)).sort((x,y)=>x-y),tag=[A.join(','),B.join(',')].sort()[0];t.set(tag,A);}return [...t.values()];});
 const triples=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)triples.push([a,b,c]);
 const forbidden=triples.map(Y=>{const O=S.filter(x=>!Y.includes(x)),E=O.flatMap((x,i)=>O.slice(i+1).map(t=>edge(x,t)));return Y.map(v=>C[v].map(A=>{const U=Y.filter(x=>x!==v),color=A.includes(edge(...U)),bad=E.filter(e=>A.includes(e)!==color);if(bad.length!==1)throw Error('wrong pentagon parity');return bad[0];}));});
 const histogram={},histByBad={},good=[],rep=Array(6);function go(j){if(j<6){for(let k=0;k<6;k++){rep[j]=k;go(j+1);}return;}let failures=0;for(let i=0;i<20;i++){const e=triples[i].map((v,j)=>forbidden[i][j][rep[v]]);if(new Set(e).size===3)failures++;}
 histogram[failures]=(histogram[failures]||0)+1;if(!failures)good.push(rep.slice());}go(0);
 return {choices:C,triples,histogram,good};}

function centralPencilOrbits(C,A,perms){const name=(v,f)=>{const e=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)if(a!==v&&b!==v)e.push(6*a+b);return [f.slice().sort((a,b)=>a-b).join(','),e.filter(x=>!f.includes(x)).join(',')].sort()[0];},index=C.map((p,v)=>new Map(p.map((s,i)=>[name(v,s),i]))),act=perms.map(g=>C.map((opts,v)=>opts.map(p=>index[g[v]].get(name(g[v],p.map(e=>{const x=g[Math.floor(e/6)],y=g[e%6];return 6*Math.min(x,y)+Math.max(x,y);}))))));
 const seen=new Set,out=[];for(const z of A){if(seen.has(z.join('')))continue;const orb=new Set;for(let i=0;i<perms.length;i++){const w=[];for(let v=0;v<6;v++)w[perms[i][v]]=act[i][v][z[v]];orb.add(w.join(''));}for(const k of orb)seen.add(k);out.push({z,n:orb.size});}return out;
}

function netConditions(C,choice){
 const V=[0,1,2,3,4,5],e=(a,b)=>6*Math.min(a,b)+Math.max(a,b),edges=V.flatMap((a,i)=>V.slice(i+1).map(b=>e(a,b))),triples=V.flatMap((a,i)=>V.slice(i+1).flatMap(b=>V.slice(b+1).map(c=>[a,b,c]))),pairs=edges.flatMap((a,i)=>edges.slice(0,i).map(b=>[b,a])),perm=a=>a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(z=>[x,...z])):[[]];
 const groups=triples.map(T=>{const U=V.filter(x=>!T.includes(x)),A=[e(T[0],T[1]),e(T[0],T[2]),e(T[1],T[2])];return perm(U).map(P=>A.concat(T.map((x,i)=>e(x,P[i]))));});
 const pentagons=V.flatMap(v=>{const a=C[v][choice[v]],b=edges.filter(q=>Math.floor(q/6)!==v&&q%6!==v&&!a.includes(q));return[a,b];});
 const vars=groups.flat(),matrix=triples.map((_,i)=>vars.map((_,j)=>Math.floor(j/6)===i?1:0).concat(1));
 for(const [a,b] of pairs){const h=pentagons.filter(p=>p.includes(a)&&p.includes(b)).length;matrix.push(vars.map(p=>p.includes(a)&&p.includes(b)?1:0).concat(4-h));}
 return {groups,pairs,pentagons,matrix};
}


function solveNets(m,cap=1e7){
 const rows=m.matrix.slice(20).map(row=>{let target=row[120];const pairs=[];for(let i=0;i<20;i++){let q=0;for(let j=0;j<6;j++)q|=row[6*i+j]<<j;if(q===63)target--;else if(q)pairs.push([i,q]);}return {target,pairs};});
 const population=Array.from({length:64},(_,i)=>i.toString(2).split('1').length-1),answers=[];let nodes=0;
 function go(S){if(++nodes>cap)return;
 while(true){let change=false;for(const {target,pairs} of rows){let min=0,max=0;for(const [i,q] of pairs){const v=S[i]&q;if(v){max++;if(v===S[i])min++;}}
 if(min>target||max<target)return;if(min===target||max===target){const want=max===target;for(const [i,q] of pairs){const d=S[i]&q;if(d&&d!==S[i]){S[i]=want?d:S[i]^d;change=true;}}}}
 if(!change)break;}
 let best=7,pos=-1;for(let i=0;i<20;i++){const d=population[S[i]];if(d>1&&d<best){best=d;pos=i;}}
 if(pos<0){answers.push(Array.from(S,x=>31-Math.clz32(x)));return;}
 let left=S[pos];while(left){const b=left&-left;left^=b;const copy=S.slice();copy[pos]=b;go(copy);if(nodes>cap)return;}}
 go(new Uint8Array(20).fill(63));return {nodes,complete:nodes<=cap,solutions:answers};
}

function projectedModel(edgeNames,raw,allPerms){const rows=raw.map(q=>({f:q.f<0?-1:60+q.f,edges:[...q.e].sort((a,b)=>a-b)})).sort((a,b)=>a.f-b.f||a.edges.join(',').localeCompare(b.edges.join(',')));
 const tag=(f,e)=>f+'/'+e.map(x=>String.fromCharCode(65+x)).sort().join(''),keys=rows.map(r=>tag(r.f,r.edges)),set=new Set(keys),perms=[];let canonical=null;
 for(const v of allPerms){const e=edgeNames.map(n=>edgeNames.indexOf([v[+n[0]],v[+n[1]]].sort((a,b)=>a-b).join(''))),newKeys=rows.map(q=>tag(q.f<0?-1:60+v[q.f-60],q.edges.map(j=>e[j]))),repr=newKeys.slice().sort().join(';');if(canonical===null||repr<canonical)canonical=repr;if(newKeys.every(k=>set.has(k)))perms.push({v,e,r:newKeys.map(k=>keys.indexOf(k))});}
 return {rows,edges:edgeNames,canonical,perms};
}

const V=[0,1,2,3,4,5],perm=q=>q.length?q.flatMap(x=>perm(q.filter(y=>x!==y)).map(t=>[x,...t])):[[]],S=perm(V),p=pentagonChoices(),good=centralPencilOrbits(p.choices,p.good,S);
assert.deepEqual(good.map(z=>z.n).sort((a,b)=>a-b),[144,360,360]);
for(const spec of good)assert.deepEqual(solveNets(netConditions(p.choices,spec.z)).solutions,[]);
const all=Array.from({length:46656},(_,j)=>{let n=j,out=[];for(let i=0;i<6;i++){out.push(n%6);n=Math.floor(n/6);}return out;});
const orb=centralPencilOrbits(p.choices,all,S),classes=new Map,edges=V.flatMap((i,k)=>V.slice(k+1).map(j=>''+i+j)),edgeIndex=e=>edges.indexOf(''+Math.floor(e/6)+e%6);let count=0,nodes=0;
for(const item of orb){const m=netConditions(p.choices,item.z),z=solveNets(m);assert(z.complete);nodes+=z.nodes;count+=item.n*z.solutions.length;for(const sol of z.solutions){const rows=m.pentagons.map((q,i)=>({f:Math.floor(i/2),e:q.map(edgeIndex)})).concat(sol.map((c,i)=>({f:-1,e:m.groups[i][c].map(edgeIndex)})));const g=projectedModel(edges,rows,S);classes.set(g.canonical,g.perms.length);}}
const sizes=[...classes.values()].sort((a,b)=>a-b);assert.deepEqual([orb.length,nodes,count,sizes],[87,1747,336,[6,8,8,24,120]]);
console.log(JSON.stringify({labelled:46656,ordinaryTripleParityCompatible:p.good.length,compatibleOrbitSizes:good.map(z=>z.n),pentagonOrbits:orb.length,netNodes:nodes,labelledBalancedSkeletons:count,automorphismOrders:sizes}));
