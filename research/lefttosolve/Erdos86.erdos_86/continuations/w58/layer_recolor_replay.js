// Exact integer replay.
function replay(){
 const pop=x=>{let n=0;while(x){x&=x-1n;n++;}return n};
 const bit=(h,k)=>!!(h>>BigInt(k)&1n);
 const assert=(x,m)=>{if(!x)throw Error(m)};
 function cube(n){
  const es=[],idx=new Map(),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){idx.set(i+":"+x,es.length);es.push([i,x]);}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){
   const e=[idx.get(i+":"+x),idx.get(i+":"+(x|1<<j)),idx.get(j+":"+x),idx.get(j+":"+(x|1<<i))];
   faces.push({e,mask:e.reduce((p,k)=>p|(1n<<BigInt(k)),0n)});
  }
  const sf=h=>faces.every(f=>(h&f.mask)!==f.mask);
  const em=h=>faces.filter(f=>!(h&f.mask)).length;
  const bits=h=>es.map((_,i)=>i).filter(i=>bit(h,i));
  return {n,es,idx,faces,sf,em,bits};
 }
 function constraint(c,A,B){
  const D=A^B,U=A|B,adj=Array.from({length:c.es.length},()=>[]);
  const add=(a,b,kind,face)=>{adj[a].push({v:b,kind,face});adj[b].push({v:a,kind,face})};
  for(let fi=0;fi<c.faces.length;fi++){
   const f=c.faces[fi],d=f.e.filter(k=>bit(D,k));
   for(const [a,b] of [[f.e[0],f.e[1]],[f.e[2],f.e[3]]])if(bit(D,a)&&bit(D,b))add(a,b,"parallel",fi);
   if((U&f.mask)===f.mask&&d.length===2&&c.es[d[0]][0]!==c.es[d[1]][0])add(d[0],d[1],"hard",fi);
  }
  const col=Array(c.es.length).fill(-1),parent=Array(c.es.length).fill(-1),comp=Array(c.es.length).fill(-1);
  let kcomp=0;
  for(let k=0;k<c.es.length;k++)if(bit(D,k)&&col[k]<0){
   col[k]=0;comp[k]=kcomp;const q=[k];
   for(let i=0;i<q.length;i++)for(const e of adj[q[i]]){
    const v=e.v;
    if(col[v]<0){col[v]=1-col[q[i]];parent[v]=q[i];comp[v]=kcomp;q.push(v);}
    else if(col[v]===col[q[i]]){
     let a=q[i],b=v,pa=[],pb=[];while(a>=0){pa.push(a);a=parent[a]}while(b>=0){pb.push(b);b=parent[b]}
     const t=pa.find(x=>pb.includes(x));
     const cyc=[...pa.slice(0,pa.indexOf(t)+1),...pb.slice(0,pb.indexOf(t)).reverse()];
     assert(cyc.length%2===1&&new Set(cyc).size===cyc.length,"bad odd cycle");
     const cycle=cyc.map((x,i)=>{
      const link=adj[x].find(e=>e.v===cyc[(i+1)%cyc.length]);
      assert(link,"odd cycle missing edge");
      return {edge:c.es[x],link:link.kind,face:link.face};
     });
     return {ok:false,cycle};
    }
   }
   kcomp++;
  }
  return {ok:true,col,comp,kcomp};
 }
 const c3=cube(3),valid=[];
 for(let x=0n;x<4096n;x++)if(c3.sf(x))valid.push(x);
 const max=valid.filter(x=>pop(x)===9),near=valid.filter(x=>pop(x)>=8);
 const stats={q3MaxPairs:0,q3MaxBad:0,q3NearPairs:0,q3NearBad:0,q3SamplePairs:0,q3SampleBad:0,q3FirstBad:null,q4MaxPairs:0,q4MaxBad:0};
 const test=(A,B,cat)=>{
  stats[cat+"Pairs"]++;const z=constraint(c3,A,B);
  if(!z.ok){stats[cat+"Bad"]++;if(!stats.q3FirstBad)stats.q3FirstBad={A:A.toString(16),B:B.toString(16),cycle:z.cycle}}
 };
 for(const A of max)for(const B of max)test(A,B,"q3Max");
 for(const A of near)for(const B of near)test(A,B,"q3Near");
 for(let t=0;t<15000;t++)test(valid[(t*113+7)%valid.length],valid[(t*271+19)%valid.length],"q3Sample");
 const c4=cube(4),ma=[],all=(1n<<32n)-1n;
 function pm(rem,missing){if(!rem){const h=all&~missing;if(c4.sf(h))ma.push(h);return;}let x=0;while(!(rem>>x&1))x++;for(let j=0;j<4;j++){let y=x^(1<<j);if(rem>>y&1)pm(rem&~(1<<x)&~(1<<y),missing|1n<<BigInt(c4.idx.get(j+":"+Math.min(x,y))));}}
 pm(65535,0n);assert(ma.length===8,"Q4 maxima");
 for(const A of ma)for(const B of ma){stats.q4MaxPairs++;if(!constraint(c4,A,B).ok)stats.q4MaxBad++;}
 const recolor={pairs:0,colorings:0,legalColorings:0,cutIdentityChecks:0,parityProductChecks:0,parityVariants:0};
 function recolorCheck(c,A,B){
  recolor.pairs++;
  const P=A&B,D=A^B,U=A|B,d=c.bits(D);
  let zero=0,one=0,two=0,three=0;
  for(const f of c.faces)if(!(f.mask&P)){
   const k=pop(f.mask&U);
   if(k===0)zero++;else if(k===1)one++;else if(k===2)two++;else if(k===3)three++;
  }
  for(let code=0;code<2**d.length;code++){
   const X=d.reduce((p,k,i)=>p|((code>>i&1)?1n<<BigInt(k):0n),0n);
   const AA=P|X,BB=P|(D&~X);
   const hard=c.faces.every(f=>(f.mask&U)!==f.mask||((f.mask&X)!==0n&&(f.mask&D&~X)!==0n));
   assert(hard===(c.sf(AA)&&c.sf(BB)),"hard NAE equivalence");
   recolor.colorings++;
   if(!hard)continue;
   recolor.legalColorings++;
   let cut=0;
   for(const f of c.faces)if(!(f.mask&P)){
    const k=pop(f.mask&U);if(k===2||k===3){const a=pop(f.mask&X);cut+=(k===2?2:1)*a*(k-a);}
   }
   assert(2*(c.em(AA)+c.em(BB))===2*(2*zero+one+two+three)-cut,"exact weighted cut");
   recolor.cutIdentityChecks++;
  }
  const z=constraint(c,A,B);
  if(!z.ok)return;
  const total=2**z.kcomp;
  let pred=0;
  for(const f of c.faces)if(!(f.mask&P)){
   const ds=f.e.filter(k=>bit(D,k));
   if(!ds.length){pred+=2*total;continue;}
   const seen=new Map();let inconsistent=false;
   for(const k of ds){const p=z.comp[k];if(seen.has(p)&&seen.get(p)!==z.col[k])inconsistent=true;seen.set(p,z.col[k]);}
   if(!inconsistent)pred+=2**(z.kcomp+1-seen.size);
  }
  let actual=0;
  for(let v=0;v<total;v++){
   let X=0n;for(const k of d)if(z.col[k]^(Math.floor(v/2**z.comp[k])%2))X|=1n<<BigInt(k);
   const AA=P|X,BB=P|(D&~X);assert(c.sf(AA)&&c.sf(BB),"parity product not legal");actual+=c.em(AA)+c.em(BB);recolor.parityVariants++;
  }
  assert(actual===pred,"parity expectation");recolor.parityProductChecks++;
 }
 for(const A of max)for(const B of max)recolorCheck(c3,A,B);
 for(let t=0;t<512;t++)recolorCheck(c3,valid[(t*113+7)%valid.length],valid[(t*271+19)%valid.length]);
 const c5=cube(5),H=0xb6df79ef7a97e95ebff4n;
 assert(pop(H)===56&&c5.sf(H),"Q5 witness");
 const perms=[];function pp(a,b){if(!b.length)perms.push(a);else for(let i=0;i<b.length;i++)pp([...a,b[i]],b.filter((_,j)=>j!==i));}pp([],[0,1,2,3,4]);
 const tr=(x,p)=>p.reduce((s,j,i)=>s|((x>>i&1)<<j),0);
 const q5={H:"0x"+H.toString(16),total:0,distinct:0,bad:0,translationsBad:0,first:null};
 const seen=new Set();
 for(const p of perms)for(let t=0;t<32;t++){
  let J=0n;
  for(const k of c5.bits(H)){const [i,x]=c5.es[k],j=p[i],y=(tr(x,p)^t)&~(1<<j);J|=1n<<BigInt(c5.idx.get(j+":"+y))}
  assert(pop(J)===56&&c5.sf(J),"automorphism");
  seen.add(J.toString());const z=constraint(c5,H,J);q5.total++;
  if(!z.ok){q5.bad++;if(p.every((x,i)=>x===i))q5.translationsBad++;if(!q5.first)q5.first={p,t,J:"0x"+J.toString(16),cycle:z.cycle};}
 }
 q5.distinct=seen.size;
 return {stats,recolor,q5};
}
console.log(JSON.stringify(replay(),null,2));
