function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function orderedStar(h,b,d){
 const F=field7(),all=Array.from({length:49},(_,j)=>j),shell=all.filter(v=>F.norm(v)===h),cap=Array(7).fill(0);for(let v of shell)cap[v%7]++;
 const arr=[];for(let s=0;s<1<<b;s++){let a=[];for(let i=0;i<b;i++)if(s>>i&1)a.push(i);if(a.length===d)arr.push(a)}
 const allowedBy=new Map(); const ranks=[],counts={total:0,symmetric:0,perpendicular:0},out=new Map();
 for(const A of arr)for(const br of arr)for(const cr of arr)for(const D of arr){const B=br.slice().reverse(),C=cr.slice().reverse();counts.total++;
 // Identify centrally reflected pairs by exchanged pin ranges.
 let I=Array(d).fill(0),J=Array(d).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(A[i]===D[j]&&B[i]===C[j])I[i]=J[j]=1;
 if(I.some((n,i)=>n&&J[i]))continue;counts.symmetric++;
 let perp=0;for(let i=0;i<d;i++)if((A[i]===B[i]&&C[i]===D[i])||(A[i]===C[i]&&B[i]===D[i]))perp++;
 if(perp>1)continue;counts.perpendicular++;ranks.push([A,B,C,D])
 }
 let assignments=0,success=0,glob=[];
 function gen(L){if(L.length<b){for(let x=0;x<7;x++)gen(L.concat(x));return}assignments++;
 let nwin=0;for(let s of ranks){const [A,B,C,D]=s;let ct=Array(7).fill(0),ok=true;for(let i=0;i<d;i++){
  let x=(L[A[i]]-L[B[i]]+7)%7,xx=(L[C[i]]-L[D[i]]+7)%7,t=(L[A[i]]-L[C[i]]+7)%7;if(x!==xx||!cap[t]||++ct[x]>cap[x]){ok=false;break}
 }if(!ok)continue;let k=ct.join('');if(!out.has(k))out.set(k,{ct,LS:L.slice(),r:s});if(!allowedBy.has(k))allowedBy.set(k,new Set()); allowedBy.get(k).add(L.join(""));nwin++;success++}
 if(nwin)glob.push({L,count:nwin})
 }
 gen([0]);return {h,b,d,shell,counts,assignments,success,possible:out.size,patterns:[...out.values()],goodL:glob.length,vals:Object.fromEntries([...allowedBy].map(([k,s])=>[k,[...s]]))}
}
const ranks1=orderedStar(1,5,4),ranks3=orderedStar(3,5,4);
function globalStarTables(F,real,non){
 const V=[...Array(49).keys()],dirs=V.filter(x=>F.norm(x)===1),ls=[real,non],tabs=[],inds=[],axes={},all=[];
 for(let h=1;h<7;h++){let sq=[1,2,4].includes(h),dict=ls[sq?0:1].vals,vals=[...new Set(Object.values(dict).flat())],ix=new Map(vals.map((a,i)=>[a,1n<<BigInt(i)])),map=new Map(Object.entries(dict).map(([a,v])=>[a,v.reduce((s,z)=>s|ix.get(z),0n)])),uni=(1n<<BigInt(vals.length))-1n;all[h]=uni;
 const r=V.slice(1,7).find(x=>x*x*(sq?1:3)%7===h),ir=F.inv(r),A=V.filter(x=>F.norm(x)===h);for(let [i,x]of A.entries())inds[x]=1<<i;
 tabs[h]=Array.from({length:256},(_,ms)=>{let sel=A.filter((_,j)=>ms>>j&1);if(sel.length<4)return dirs.map(()=>uni);if(sel.length>4)return dirs.map(()=>0n);return dirs.map(u=>{let c=Array(7).fill(0);for(let x of sel)c[F.dot(F.mul(x,ir),u)]++;return map.get(c.join(''))||0n})})}
return {all,inds,tabs,dirs}}
function globalCompatible(C,sm,table,full=false){
 const dirs=table.dirs,hues=[1,2,3,4,5,6],cells=C.map(x=>hues.map(h=>table.tabs[h][sm[x][h]])),G=table.all.slice(1),Ax=C.map(()=>255),count=v=>{let m=0;while(v){m++;v&=v-1}return m};let calls=0;
 function solve(ax,g){calls++;for(;;){let ch=false;for(let x=0;x<C.length;x++){let a=ax[x],ag=Array(6).fill(0n);for(let id=0;id<8;id++)if(a>>id&1){if(cells[x].some((row,h)=>!(row[id]&g[h]))){a^=1<<id;continue}for(let h=0;h<6;h++)ag[h]|=cells[x][h][id]}if(!a)return false;if(a!==ax[x]){ax[x]=a;ch=true}for(let h=0;h<6;h++){const z=ag[h]&g[h];if(!z)return false;if(z!==g[h]){g[h]=z;ch=true}}}if(!ch)break}
 if(!full)return true;let best=null;for(let x=0;x<C.length;x++){let a=ax[x],opts=[];for(let j=0;j<8;j++)if(a>>j&1){let v=cells[x].map((d,h)=>d[j]&g[h]);if(v.every((y,h)=>y===g[h])){opts=[];break}if(!opts.some(o=>o.every((y,h)=>y===v[h])))opts.push(v)}if(opts.length&&(!best||opts.length<best.length))best=opts}if(!best)return true;for(let v of best)if(solve(ax.slice(),v))return true;return false}
 return {ok:solve(Ax,G),calls}}function masksForStars(F,possSquare,possNon){
 const A=Array.from({length:49},(_,v)=>v),os=[1,7,16,19],by=Array(7),index=Array(49);
 for(let h=1;h<7;h++){
 const sq=[1,2,4].includes(h),r=A.slice(1,7).find(v=>(v*v*(sq?1:3))%7===h),inv=F.inv(r),U=A.filter(v=>F.norm(v)===h),S=new Set((sq?possSquare:possNon).map(x=>x.join(''))),cap=4;
 U.forEach((v,j)=>index[v]=1<<j);by[h]=Array.from({length:256},(_,m)=>{
 const V=U.filter((v,j)=>m>>j&1);if(V.length<cap)return 15;if(V.length>cap)return 0;
 let a=0;for(let k=0;k<4;k++){const ct=Array(7).fill(0);for(let v of V)ct[F.dot(F.mul(v,inv),os[k])]++;if(S.has(ct.join('')))a|=1<<k}return a})
 }return {by,index}
}
function starSearch(e,sz,K,limit=100000,only=0,extra=true) {
 const F=field7(),V=Array.from({length:49},(_,i)=>i),cap=[0,4,4,4,4,4,4],bits=V.map(i=>1n<<BigInt(i)),ALL=(1n<<49n)-1n,idx=new Map(bits.map((v,i)=>[v,i])),center=Array.from({length:49},()=>new Uint8Array(7)),axes=V.map((v,i)=>V.filter(x=>x!==v));const norm=V.map(x=>V.map(y=>F.norm(F.sub(x,y)))),shell=V.map(x=>Array.from({length:7},(_,h)=>V.reduce((m,y)=>norm[x][y]===h?m|bits[y]:m,0n)));
 const lines=[],li=V.map(()=>[]);for(let a of [1,7,8,9,10,11,12,13]){const used=new Set;for(let x of V)if(!used.has(x)){const l=Array.from({length:7},(_,i)=>F.add(x,F.mul(i,a)));const k=lines.length;for(let v of l){used.add(v);li[v].push(k)}lines.push(l)}}
 const chart=masksForStars(F,[[2,1,0,0,0,0,1],[2,0,1,0,0,1,0],[0,0,2,0,0,2,0],[2,0,2,0,0,0,0],[2,0,0,0,0,2,0],[0,1,1,0,0,1,1]],[[0,2,0,0,0,0,2],[0,0,0,2,2,0,0],[0,1,0,1,1,0,1],[0,0,0,2,0,0,2],[0,2,0,0,2,0,0],[0,2,0,2,0,0,0],[0,0,0,0,2,0,2]]),sm=V.map(()=>new Uint8Array(7)),cbits=V.map(x=>V.map(y=>chart.index[F.sub(y,x)]||0));
 const glob=globalStarTables(F,ranks1,ranks3);let fulls=0,refuted=0;
function state(x){let m=15;for(let h=1;h<7;h++)m&=chart.by[h][sm[x][h]];return m}
 const ld=new Int8Array(56),lm=lines.map(r=>r.reduce((m,x)=>m|bits[x],0n)), C=[],history=[];let remaining=ALL;
 const tab=Array.from({length:65536},(_,i)=>{let n=i,a=0;while(n){n&=n-1;a++}return a});
 function pc(m){return tab[Number(m&65535n)]+tab[Number((m>>16n)&65535n)]+tab[Number((m>>32n)&65535n)]+Number(m>>48n)}
 function take(x){for(const v of C){sm[v][norm[v][x]]|=cbits[v][x];sm[x][norm[v][x]]|=cbits[x][v]}for(const v of C)center[v][norm[v][x]]++;for(const v of C)center[x][norm[x][v]]++;for(const h of li[x])ld[h]++;C.push(x)}
 function drop(){const x=C.pop();for(const v of C){sm[v][norm[v][x]]^=cbits[v][x];sm[x][norm[v][x]]^=cbits[x][v]}for(const v of C){center[v][norm[v][x]]--;center[x][norm[x][v]]--}for(const h of li[x])ld[h]--}
 function rootKeys(){const seen=new Set(),keys=[];for(let s=0;s<128;s++)if(!seen.has(s)&&pc(BigInt(s))===sz){const A=V.slice(0,7).filter(v=>s>>v&1);keys.push(A);for(let u=1;u<7;u++)for(let a=0;a<7;a++)seen.add(A.reduce((m,x)=>m|1<<((a+u*x)%7),0))}return keys}
 function upper(P,need){let p=pc(P);if(p<need)return false;if(p===need)return true;
 for(let x of C){let loss=0;for(let h=1;h<7;h++){const avail=pc(P&shell[x][h]),a=cap[h]-center[x][h];if(avail>a)loss+=avail-a}if(p-loss<need)return false}
 return true}
 function allowed(x){for(let h=1;h<=6;h++){let q=0;for(let v of C)if(norm[v][x]===h)q++;if(q>cap[h])return false}return true}
 function pruned(P,x){if(C.some(v=>!state(v)))return 0n;P&=~bits[x];for(let j of li[x])if(ld[j]>=sz)P&=~lm[j];for(let v of C){if(v===x){for(let h=1;h<=6;h++)if(center[v][h]>=cap[h])P&=~shell[v][h]}else{let h=norm[v][x];if(center[v][h]>=cap[h])P&=~shell[v][h]}}
 for(let m=P;m;){const b=m&-m;m-=b;const j=idx.get(b);if(!allowed(j))P&=~b}return P}
 let nodes=0,capped=false,witness=null,counts={},lower=0;
 function rec(P){if(++nodes>limit){capped=true;return true}const n=C.length,need=K-n;counts[n]=(counts[n]||0)+1;lower=Math.max(n,lower);if(!need){if(C.some(v=>!state(v)))return false;fulls++;if(!globalCompatible(C,sm,glob,true).ok){refuted++;return false}witness=C.slice();return true}if(!upper(P,need))return false;
 let vs=[];for(let m=P;m;){let b=m&-m;m-=b;const x=idx.get(b);let w=0;for(let v of C){const h=norm[v][x],ts=cap[h]-center[v][h];w+=ts===1?pc(P&shell[v][h])*5:ts===2?pc(P&shell[v][h]):0}vs.push([x,w])}vs.sort((a,b)=>b[1]-a[1]||b[0]-a[0]);
 for(let [x]of vs){if(!upper(P,need))return false;P&=~bits[x];take(x);let Q=pruned(P,x);if(rec(Q))return true;drop()}return false}
 const keys=rootKeys(),root=keys[only];if(!root)return {noSuch:true};
 let line=V.slice(0,7).map(t=>F.mul(e,t)), P=ALL;for(const x of root.map(t=>F.mul(e,t))){take(x);P=pruned(P,x)}for(const x of line)P&=~bits[x];if(C.some(x=>[1,2,3,4,5,6].some(h=>center[x][h]>cap[h])))return {invalid:true,root};rec(P);
 return {e,sz,K,root,keys:keys.length,nodes,counts,capped,witness,lower,fulls,refuted}
}
const out=[];for(const s of [5,4,6,7])for(const e of [22,1])for(const i of (s===4?[0,1]:[0])){const q=starSearch(e,s,18,8500000,i);if(q.capped||q.witness)throw Error('unresolved');out.push(q)}console.log(JSON.stringify(out,null,2));
