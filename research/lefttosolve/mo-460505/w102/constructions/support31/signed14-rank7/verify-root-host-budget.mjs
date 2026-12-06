// Independent exact replay of the root-generated host missing-residue-pair budget.
// Derive the fourteen frame residues using FREE-HYPERPLANE-FRAME.md and graph14-4 form 3.
// All finite counts independently match the Python root-triple spanning enumeration.
function verifyRootHostBudget() {
  const R=['12122121','12121212','12212112','12211221','11112222','11221122','11222211','12122112','12212211','12111222','11212122','12221121','11122221','11221212'];
  const norm=v=>{const w=v.map(x=>(x+6)%3),k=w.find(x=>x)||0;return w.map(x=>x*k%3).join('')};
  const plus=(v,w,k=1)=>norm([...v].map((x,i)=>+x+k*(+w[i])));
  function* comb(xs,n,s=0,p=[]){if(!n){yield p;return}for(let i=s;i<=xs.length-n;i++)yield*comb(xs,n-1,i+1,[...p,xs[i]])}
  const P=[];for(let a=1;a<6561;a++){const v=Array.from({length:8},(_,i)=>Math.floor(a/3**i)%3);if(v.find(x=>x)==1&&v.reduce((s,x)=>s+x,0)%3==0)P.push(v.join(''))}
  const idx=new Map(P.map((v,i)=>[v,i]));const bit=v=>1n<<BigInt(idx.get(v)), mask=vs=>vs.reduce((a,v)=>a|bit(v),0n);
  const pop=a=>{let n=0;while(a){a&=a-1n;n++}return n};
  const Rs=new Set(R), labels=new Map();let ni=0;for(const [u,v] of comb(R,2)){for(let k=1;k<=2;k++){const p=plus(u,v,k);if(labels.has(p)||Rs.has(p))throw Error("residue secant overlap");labels.set(p,ni)}ni++}
  if(P.length!==1093||labels.size!==182)throw Error("domain");const Em=mask([...labels.keys()]), X=new Set(P.filter(v=>!Rs.has(v)&&!labels.has(v)));
  const ids=[0,1,2,3,4,5,6,7], root=new Set([...comb(ids,2)].map(([i,j])=>Array.from({length:8},(_,k)=>k===i?1:k===j?2:0).join('')));
  const cap=q=>{const s=new Set(q);for(const [u,v] of comb(q,2))for(let k=1;k<=2;k++)if(s.has(plus(u,v,k)))return false;return true};
  const cs=[], keys=new Set();
  for(const A of comb(ids,4))cs.push([A]);
  for(const A of comb(ids,3))for(const B of comb(ids.filter(i=>!A.includes(i)),2))cs.push([A,B]);
  for(const I of comb(ids,6))for(const A of comb(I.slice(1),1)){const B=[I[0],A[0]],J=I.filter(x=>!B.includes(x));for(const C of comb(J.slice(1),1))cs.push([B,[J[0],C[0]],J.filter(x=>x!==J[0]&&x!==C[0])])}
  const L=[], single={}, triple={}, allowed={};
  const bump=(o,k)=>o[k]=(o[k]||0)+1;
  for(const C of cs){const used=C.flat(), U=P.filter(v=>ids.every(i=>used.includes(i)||v[i]==='0')&&C.every(B=>B.reduce((s,i)=>s+(+v[i]),0)%3===0));if(U.length!==13||keys.has(U.join(',')))throw Error("plane");keys.add(U.join(','));const Q=[...comb(U.filter(p=>X.has(p)),4)].filter(cap);if(!Q.length)continue;
    if(U.some(v=>Rs.has(v)))throw Error("residue in root plane");
    let M=0n;for(const v of U)if(labels.has(v))M|=1n<<BigInt(labels.get(v));
    const n=U.filter(v=>root.has(v)).length,f=8-used.length; if(pop(M)!==U.filter(v=>labels.has(v)).length)throw Error("duplicate missing pair");
    bump(single,`${n},${f},${pop(M)}`);for(const q of Q)bump(allowed,`${n},${f},${q.map(v=>[...v].filter(c=>c==='0').length).sort().join('')}`);
    L.push({U:mask(U),Q,n,f,M});
  }
  if(cs.length!==1050||L.length!==826)throw Error("plane count");
  const allQ=[...new Set(L.flatMap(o=>o.Q.flat()))], forb=new Map();
  for(const v of allQ){let b=0n;for(const t of allQ)if(t!==v&&(Rs.has(plus(v,t))||Rs.has(plus(v,t,2))))b|=bit(t);forb.set(v,b)}
  for(const a of L)a.Q=a.Q.map(q=>[mask(q),q.reduce((s,v)=>s|forb.get(v),0n)]);
  const hist={};
  for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){const a=L[i],b=L[j];if(a.f+b.f>5)continue;const common=a.U&b.U;if(common&Em||common&&(common&(common-1n)))continue;const m=pop(a.M|b.M);if(m>13)continue;
    if(!a.Q.some(([q,f])=>(q&common)===common&&b.Q.some(([t,g])=>(t&common)===common&&!(f&t))))continue;
    bump(hist,`${Math.min(a.n,b.n)},${Math.max(a.n,b.n)},${m}`);
  }
  for(const T of comb(R,3)){
    const U=new Set();for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if(a||b||c)U.add(norm([...T[0]].map((x,i)=>a*(+x)+b*(+T[1][i])+c*(+T[2][i]))));
    if(U.size!==13||[...U].filter(p=>Rs.has(p)).length!==3)throw Error("triple plane");
    const e=[...U].filter(p=>labels.has(p)).length-6,q=[...U].filter(p=>X.has(p)).length,n=[...U].filter(p=>root.has(p)).length;
    bump(triple,`${e},${q},${n}`);
  }
  const eq=(a,b)=>JSON.stringify(Object.entries(a).sort())===JSON.stringify(Object.entries(b).sort());
  if(!eq(single,{'3,2,4':84,'3,2,7':196,'3,2,8':84,'4,3,7':392,'6,4,7':42,'6,4,9':28}))throw Error("single mismatch");
  if(!eq(hist,{'3,3,7':84,'3,3,8':2604,'3,3,10':504,'3,3,11':11088,'3,3,12':4872,'3,3,13':1764,'3,4,10':1008,'3,4,11':19152,'3,4,12':672,'3,4,13':3920}))throw Error("pair mismatch");
  if(!eq(triple,{'0,4,1':168,'1,3,2':84,'1,3,0':56,'0,4,0':56}))throw Error("triple mismatch");
  return {planes:cs.length,cap_eligible_planes:L.length,single,cap_patterns:allowed,cap_compatible_pair_histogram:hist,residue_triple_planes:triple};
}
console.log(JSON.stringify(verifyRootHostBudget(),null,2));
