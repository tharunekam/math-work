// Partial-cover slot disjointness, simultaneous affine companions, and cross packing.
const m=x=>(x%3+3)%3, dec=(x,n)=>Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3), enc=v=>v.reduceRight((a,b)=>3*a+m(b),0);
const V=Array.from({length:729},(_,i)=>dec(i,6)), W=V.slice(0,243).map(v=>v.slice(0,5)), sub=V.map(a=>V.map(b=>enc(a.map((x,i)=>x-b[i])))), neg=V.map(a=>enc(a.map(x=>-x))), dir=x=>Math.min(x,neg[x]);
const G=V.map(v=>enc([v[0],v[1]+v[0],v[2]+v[1],v[3],v[4]+v[3],v[5]+v[4]]));
const g=W.map(v=>enc([v[0],v[1]+v[0],v[2]+v[1],v[3],v[4]+v[3]]));
const proj=W.map(v=>enc([v[0],v[1],v[3],v[4]])), P=Array.from({length:81},(_,i)=>dec(i,4)), gp=P.map(v=>enc([v[0],v[1]+v[0],v[2],v[3]+v[2]]));
const slot=proj.map(p=>Math.min(p,gp[p],gp[gp[p]]));
const lab=x=>W[x][0]+3*W[x][3];
const orbits=[]; for(let i=0;i<243;i++)if(lab(i)&&i<Math.min(g[i],g[g[i]]))orbits.push([i,g[i],g[g[i]]]);
if(orbits.length!==72)throw Error('orbit count');
const slots=[...new Set(orbits.map(o=>slot[o[0]]))].sort((a,b)=>a-b);if(slots.length!==24)throw Error('slot count');
const sm=x=>1n<<BigInt(slots.indexOf(slot[x]));
const di=new Int16Array(729).fill(-1);let E=0n,n=0;
for(let x=1;x<729;x++)if(dir(x)===x&&dir(G[x])!==x&&di[x]<0){for(let y of [x,dir(G[x]),dir(G[G[x]])])di[y]=n;if(!V[x][0]&&!V[x][3])E|=1n<<BigInt(n);n++}
function pop(x){let n=0;while(x){x&=x-1n;n++}return n}
if(n!==120||pop(E)!==12)throw Error('direction count');
function data(K){let D=new Set(),mask=0n;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){let d=dir(sub[K[i]][K[j]]);if(!d||D.has(d)||di[d]<0)return null;D.add(d);mask|=1n<<BigInt(di[d])}
 let span=new Set([0]);for(let x of K.slice(1)){let d=sub[x][K[0]];if(span.has(d))continue;for(let a of [...span]){span.add(sub[a][d]);span.add(sub[a][neg[d]])}}
 if(span.size<243)return null;
 const labels=[K[0],K[3],K[6]].map(k=>V[k][0]+3*V[k][3]);const e=3-new Set(labels).size;if(e>1||pop(mask&E)!==3*(1+e))throw Error('E directions');
 return {mask,e};}
const reps=[[1,4,16,27,108,432,28,112,448],[1,4,16,27,108,432,57,228,642],[1,4,16,27,108,432,60,240,636],[1,4,16,27,108,432,68,236,647],[1,4,16,27,108,432,88,343,589],[1,4,16,27,108,432,91,337,592],[1,4,16,27,108,432,149,317,485],[1,4,16,82,328,583,83,332,590]];
const rows=[];
for(const [i,K0] of reps.entries())for(const [a,b] of [[1,0],[0,1],[1,1],[1,2]]){
 if(![0,1,2,3,6].includes(i))continue;
 const [c,d]=a?[1,0]:[0,1], A=K0.map(k=>{let v=V[k];return enc([0,1,2].map(j=>b*v[j]-a*v[j+3]).concat([0,1,2].map(j=>c*v[j]+d*v[j+3])))%243});
 const As=A.reduce((s,x)=>s|sm(x),0n);if(pop(As)!==3)throw Error('A slot');
 const Al=new Set(A.map(lab)); const C=orbits.map(o=>{let h=new Uint8Array(243);for(const x of A)for(const y of o)h[sub[x][y]]++;return h});
 const cand=new Map();let tested=0,slotpass=0,physical=0;
 for(let u=0;u<72;u++)for(let v=u+1;v<72;v++)for(let w=v+1;w<72;w++){
 tested++;const B=orbits[u].concat(orbits[v],orbits[w]);const Bs=sm(B[0])|sm(B[3])|sm(B[6]);if(pop(Bs)!==3||(As&Bs))continue;
 // Shared labels at distinct stabilizers must be parallel to the transformed stabilizer difference (0,1).
 if([B[0],B[3],B[6]].some(x=>Al.has(lab(x))&&lab(x)%3!==0))continue;
 slotpass++;let ok=true;for(let j=0;j<243;j++){let z=C[u][j]+C[v][j]+C[w][j];if(z===2||z>3){ok=false;break}}if(!ok)continue;
 const buckets=Array.from({length:243},()=>[]);for(let x=0;x<9;x++)for(let y=0;y<9;y++)buckets[sub[A[x]][B[y]]].push([x,y]);
 let bm=0n,bb=0n;for(const L of buckets)if(L.length===3){const p=L.map(([x])=>P[proj[A[x]]]);if(p[0].every((x,j)=>m(x+p[1][j]+p[2][j])===0)){ok=false;break}
 const [x,y,z]=L.map(p=>p[0]).sort((a,b)=>a-b),[l,r,n]=L.map(p=>p[1]).sort((a,b)=>a-b);let ba=1n<<BigInt(x*81+y*9+z),bc=1n<<BigInt(l*81+r*9+n);if((bm&ba)||(bb&bc)){ok=false;break}bm|=ba;bb|=bc}
 if(!ok)continue;
 for(let e=0;e<3;e++)for(let f=0;f<3;f++){const K=[];for(let j=0;j<3;j++){let z=[0,e,f][j];for(let l=0;l<3;l++){let x=B[3*j+l];K.push(x+243*z);z=m(z+W[x][4])}if(z!==[0,e,f][j])throw Error('lift')}
 let x=data(K);if(x===null)continue;physical++;const key=[x.mask,bm,Bs].join(':');cand.set(key,[x.mask,bm,Bs,x.e]);}
 }
 function pack(L,k){if(k===0)return true;if(L.length<k)return false;for(let j=0;j<L.length;j++){let [m,b,s]=L[j];if(pack(L.slice(j+1).filter(([n,c,t])=>!(m&n)&&!(b&c)&&!(s&t)),k-1))return true}return false}
 const L=[...cand.values()], R=L.filter(x=>x[3]===0), equal=L.filter(x=>x[3]===1);
 const mixedTriple=equal.some(([m,b,s])=>pack(R.filter(([n,c,t])=>!(m&n)&&!(b&c)&&!(s&t)),2));

 const tolabels=x=>{let c=[];for(let z=0;z<24;z++)if(x&(1n<<BigInt(z))){let p=P[slots[z]];c.push(p[0]+3*p[2])}return c.sort((a,b)=>a-b).join(',')};
 const compatible=([m,b,s],[n,c,t])=>!(m&n)&&!(b&c)&&!(s&t);
 const T=R.map(r=>tolabels(r[2])), table=new Set(), single=new Set(T);
 for(let j=0;j<R.length;j++)for(let k=j+1;k<R.length;k++)if(compatible(R[j],R[k]))table.add([T[j],T[k]].sort().join(';'));
 rows.push({i,a,b,rep:K0.filter((x,j)=>j%3===0).map(x=>V[x][0]+3*V[x][3]).sort((a,b)=>a-b).join(','),pairs:[...table].sort(),single:[...single].sort()});
}
console.log(JSON.stringify(rows));
