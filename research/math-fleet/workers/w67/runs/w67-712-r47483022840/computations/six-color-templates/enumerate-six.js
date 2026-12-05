"use strict";
function tuples(n,k,lo=0,rep=false){if(!k)return [[]];const acc=[];for(let i=lo;i<n;i++)for(const t of tuples(n,k-1,i+(rep?0:1),rep))acc.push([i,...t]);return acc;}
function perms(a){return a.length?a.flatMap((v,i)=>perms(a.toSpliced(i,1)).map(q=>[v,...q])):[[]];}
function geometry(n) {
  const ids=Array.from({length:n},(_,i)=>i),pair=tuples(n,2),tri=tuples(n,3),qs=tuples(n,4),
    words=tuples(n,3,0,true).filter(t=>t[0]!==t[2]),P=perms(ids);
  const key=t=>t.slice().sort((a,b)=>a-b).join(""),id=(A)=>new Map(A.map((t,i)=>[key(t),i])),
    pi=id(pair),ti=id(tri),wi=id(words),pow3=pair.map((_,i)=>3**i),powW=words.map((_,i)=>2**i);
  const Q=qs.map(q=>q.reduce((m,_,i)=>m|1<<ti.get(key(q.filter((_,j)=>i!==j))),0));
  const triMoves=P.map(p=>tri.map(t=>1<<ti.get(key(t.map(i=>p[i])))));
  const directedMaps=P.map(p=>pair.map(([i,j])=>{const a=p[i],b=p[j],x=pow3[pi.get(key([a,b]))];
    return [0,a<b?x:2*x,a<b?2*x:x];}));
  const parts=Math.ceil(pair.length/5),lut=[];
  for(let j=0;j<parts;j++){
    const L=new Int32Array(P.length*243);
    for(let p=0;p<P.length;p++)for(let u=0;u<243;u++){
      let c=u,a=0;for(let k=0;k<5&&5*j+k<pair.length;k++){
        a+=directedMaps[p][5*j+k][c%3];c=Math.floor(c/3);} L[p*243+u]=a;
    }lut.push(L);
  }
  function orbit(C,p){let acc=0;for(const L of lut){acc+=L[p*243+C%243];C=Math.floor(C/243);}return acc;}
  return {n,ids,pair,tri,qs,words,P,key,pi,ti,wi,pow3,powW,Q,triMoves,orbit};
}
function orientationClasses(G) {
  const {pair,P,orbit}=G,sz=3**pair.length,vis=new Uint8Array(sz),out=[];let supplied=0;
  for(let C=0;C<sz;C++){if(vis[C])continue;const aut=[];for(let p=0;p<P.length;p++){
    const image=orbit(C,p);vis[image]=1;if(image===C)aut.push(p);}
    supplied+=P.length/aut.length;out.push([C,aut]);}
  if(supplied!==sz)throw Error("incomplete orientation census");
  return out;
}
function solver(G) {
  const {n,ids,pair,tri,words,P,key,ti,wi,powW,Q,triMoves}=G;
  const full=(1<<tri.length)-1;
  const wtri=tri.map(t=>powW[wi.get(key(t))]);
  const wdir=pair.map(([a,b])=>[0,powW[wi.get(key([a,a,b]))],powW[wi.get(key([b,b,a]))]]);
  const shared=pair.map(([a,b])=>ids.map(k=>k===a||k===b?0:1<<ti.get(key([a,b,k]))));
  const incidence=Array.from({length:1<<n},(_,mask)=>pair.map((_,p)=>
    ids.reduce((s,k)=>mask&(1<<k)?s|shared[p][k]:s,0)));
  const low=x=>31-Math.clz32(x&-x);
  const old=new Map([[0,[0]]]);
  // Minimal transversals of each set of simple-four-clique constraints.
  function hits(m) {
    if(old.has(m))return old.get(m);
    const b=m&-m, q=Q[low(b)],prev=hits(m^b), already=prev.filter(s=>s&q), kept=new Set(already);
    for(const s of prev){if(s&q)continue;
      for(let bits=q;bits;bits&=bits-1){const v=s|(bits&-bits);
        // Between two candidates from old incomparable transversals which
        // missed q, containment is possible only when the candidates equal.
        if(!already.some(k=>(v&k)===k))kept.add(v);}}
    const result=[...kept];old.set(m,result);return result;
  }
  const half=1<<10,wl=new Float64Array(half),wh=new Float64Array(half);
  for(let s=1;s<half;s++){const bit=s&-s;
    wl[s]=wl[s^bit]+(wtri[low(bit)]||0);wh[s]=wh[s^bit]+(wtri[10+low(bit)]||0);}
  function transform(H,p){let k=0;while(H){const b=H&-H;k|=triMoves[p][low(b)];H^=b;}return k;}
  function process(C,aut,emit,stats) {
    const out=new Int32Array(n),blank=[];let c=C,words0=0;
    for(let k=0;k<pair.length;k++){const x=c%3,[a,b]=pair[k];c=Math.floor(c/3);
      words0+=wdir[k][x];if(x===1)out[a]|=1<<b;else if(x===2)out[b]|=1<<a;else blank.push(k);}
    if(blank.some(k=>!out[pair[k][0]]||!out[pair[k][1]]))return;
    let allowed=full;
    for(let k=0;k<tri.length;k++){const [a,b,c]=tri[k];
      if((out[a]&(1<<b))&&(out[a]&(1<<c))||(out[b]&(1<<a))&&(out[b]&(1<<c))||
        (out[c]&(1<<a))&&(out[c]&(1<<b)))allowed^=1<<k;}
    const must=blank.flatMap(k=>pair[k].map(a=>incidence[out[a]][k]));
    if(must.some(row=>!(row&allowed)))return;
    const relevant=Q.reduce((m,q,k)=>(q&allowed)===q?m|1<<k:m,0);
    const candidates=hits(relevant);
    stats.prechecked+=candidates.length;
    let owned=0,orbitTally=0;
    for(const u of candidates){
      const H=allowed^u;
      if(must.some(row=>!(row&H)))continue;
      owned++;
      let autH=1,rep=true;
      for(let s=1;s<aut.length;s++){const v=transform(H,aut[s]);if(v<H){rep=false;break;}if(v===H)autH++;}
      if(!rep)continue;
      const size=P.length/autH;
      if(!Number.isInteger(size))throw Error("nonintegral orbit");
      const mask=words0+wl[H&1023]+wh[H>>>10];
      emit([mask,size]);stats.representatives++;stats.labelled+=size;orbitTally+=aut.length/autH;
    }
    if(owned!==orbitTally)throw Error("ordinary orbit coverage failure at orientation "+C);
  }
  return process;
}
const fs=require("node:fs"),crypto=require("node:crypto");
const outfile=process.argv[2]||"six-colour-maximal-representatives.tsv";
const G=geometry(6),classes=orientationClasses(G),run=solver(G),rows=[];
const stats={representatives:0,labelled:0,prechecked:0};
for(const [C,aut] of classes)run(C,aut,row=>rows.push(row),stats);
rows.sort((a,b)=>a[0]-b[0]);
if(rows.some((r,i)=>i>0&&r[0]===rows[i-1][0]))throw Error("duplicate representative");
const data=["mask\tlabelled_multiplicity",...rows.map(row=>row.join("\t"))].join("\n")+"\n";
fs.writeFileSync(outfile,data,"ascii");
console.log(JSON.stringify({orientations:3**15,orientation_representatives:classes.length,
  ...stats,sha256:crypto.createHash("sha256").update(data,"ascii").digest("hex")},null,2));
