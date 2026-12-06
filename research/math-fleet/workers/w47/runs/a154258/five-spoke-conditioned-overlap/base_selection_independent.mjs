import {readFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
function run(rawRanks=null){
  const V=[7,11,13,17,19,23,29,31],B=[[2,0],[4,0],[0,2],[2,2],[4,2]];
  const rv=[5,5,8,9,11,12,14,9,12,14,16,21,24,14,18,20,25,27,21,26,33,35,30,37,40,45,48,62,52,68,78,93,117,125,82,91,111,139,148,120,146,184,196,163,205,220,249,265,334,134,150,180,228,243,197,238,301,321,266,336,358,406,434,546,234,284,357,381,318,401,427,484,518,651,418,526,562,638,680,858,715,762,961,1163,936,1045,1252,1550,1652,1347,1617,2011,2139,1794,2241,2375,2677,2855,3548,1590,1904,2370,2516,1746,2198,2802,2664,3362,4194,2748,3419,3635,4106,4376,5444,3927,4862,6066,7268,2521,3027,3764,4009,3365,4192,4458,5019,5355,6662,4378,5441,5799,6532,6953,8681,7276,7752,9654,11628,5156,6428,6835,7726,8234,10247,7620,9149,11441,13719,11209,11928,14881,17881,19928,12903,15537,19367,20653,17298,21619,23036,25968,27691,34596,22569,28155,30039,33882,36109,45182,37774,40290,50328,60740,26662,33323,35500,40122,42815,53449,44774,47679,59715,71810,58463,62313,77893,93824,104687,42814,53443,57017,64405,68624,86000,71793,76590,95793,115641,93814,100028,125284,151010,168679,111255,118735,148425,178978,199711,261272];
  const ck=(b,msg)=>{if(!b)throw Error(msg??"check failed")};
  const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
  const comb=(A,k)=>k===0?[[]]:A.flatMap((x,i)=>comb(A.slice(i+1),k-1).map(y=>[x,...y]));
  const subsets=A=>Array.from({length:A.length+1},(_,i)=>comb(A,i)).flat();
  const R=new Map();let j=0;for(let k=2;k<=5;k++)for(const S of comb(V,k)){if(rawRanks)ck(String(S)===String(rawRanks[j][0])&&rv[j]===rawRanks[j][1],"rank disagreement");R.set(String(S),rv[j++])}ck(j===210);
  const luc=n=>{let x=2,y=1;for(let i=0;i<n;i++)[x,y]=[y,x+y];return x};
  const factor=n=>{let out=[];for(let d=2;d*d<=n;d++)if(n%d===0){out.push(d);while(n%d===0)n/=d}if(n>1)out.push(n);return out};
  const fibseq=(p,n)=>{let a=[0,1];while(a.length<=n)a.push((a.at(-2)+a.at(-1))%p);return a};
  const profiles={};const plist={};
  for(const q of V){
    const l=luc(q);ck(Number.isSafeInteger(l*l+3));
    const ps=[...new Set([...factor(l),...factor(l*l+3)])].filter(p=>{if(p===2)return false;const f=fibseq(p,6*q+1);let t=1;while(t<=6*q&&(f[t]!==0||f[t+1]!==1))t++;return t===2*q||t===6*q}).sort((a,b)=>a-b);plist[q]=ps;
    for(let bi=0;bi<B.length;bi++){const [s,t]=B[bi];profiles[[q,bi]]=ps.map(p=>{
      const f=fibseq(p,6*q+5),xs=Array.from({length:q},(_,i)=>f[s+6*i]),ys=Array.from({length:q},(_,i)=>Number(BigInt(f[t+6*i])**2n%BigInt(p)));
      ck(new Set(xs).size===q);const m=new Map();for(let j=0;j<q;j++)for(const x of xs){const z=(x+ys[j])%p;m.set(z,(m.get(z)??0)|(1<<j))}return m;
    })}
  }
  ck(String(plist[7])==="29,211");const hist=Array(32).fill(0);
  for(let r=0;r<29;r++)for(let s=0;s<211;s++){let blocked=0;for(let b=0;b<5;b++){const [m,n]=profiles[[7,b]];if(((m.get(r)??0)|(n.get(s)??0))===127)blocked|=1<<b}ck(pop(blocked)<=1);hist[blocked]++}
  ck(hist[0]===6068&&hist[1]===15&&hist[2]===15&&[4,8,16].every(i=>hist[i]===7));
  // Independent search: no maximal-mask pruning; memoize missing digit sets and use
  // the sum of maximum possible remaining intersections as an upper bound.
  const maskChecks=[];
  for(const [q,bs] of [[13,[2,3,4]],[23,[0,2,3,4]]])for(const b of bs){
    const groups=profiles[[q,b]].map(m=>[...new Set([0,...m.values()])]).sort((a,b)=>a.length-b.length);
    let calls=0,prunes=0;const memo=groups.map(()=>new Map());
    function cover(i,missing){calls++;if(!missing)return true;if(i===groups.length)return false;if(memo[i].has(missing))return memo[i].get(missing);let mx=0;for(let j=i;j<groups.length;j++)mx+=Math.max(...groups[j].map(m=>pop(m&missing)));if(mx<pop(missing)){prunes++;memo[i].set(missing,false);return false}for(const m of groups[i])if(cover(i+1,missing&~m)){memo[i].set(missing,true);return true}memo[i].set(missing,false);return false}
    ck(!cover(0,(1<<q)-1),"full alphabet failure");maskChecks.push({q,base:B[b],calls,prunes,unique:groups.map(g=>g.length)});
  }
  const gcd=(a,b)=>{a=Math.abs(a);while(b)[a,b]=[b,a%b];return a};const rat=(n,d)=>{let g=gcd(n,d);return `${n/g}/${d/g}`};
  const rem=(U,S)=>U.filter(x=>!S.includes(x));
  function evalA(a){
    const A=new Map(V.map((q,i)=>[q,a[i]])),den=U=>U.reduce((p,q)=>p*A.get(q),1),cache=new Map();
    function L(U){if(U.length===0)return 1;let k=String(U);if(cache.has(k))return cache.get(k);const v=U[0];let n=A.get(v)*L(U.slice(1));for(const u of U.slice(1))n-=R.get(String([v,u]))*L(rem(U,[v,u]));ck(Number.isSafeInteger(n));cache.set(k,n);return n}
    function lower(U,k){const c=subsets(U).filter(S=>S.length>=3).map(S=>({S,c:R.get(String(S))*L(rem(U,S))})).sort((x,y)=>y.c-x.c);return {n:L(U)-c.slice(0,k).reduce((s,x)=>s+x.c,0),d:den(U),U,H:c.slice(0,k).map(x=>x.S),c}}
    const min=rows=>rows.reduce((a,b)=>BigInt(a.n)*BigInt(b.d)<=BigInt(b.n)*BigInt(a.d)?a:b);
    const small=min(subsets(V).filter(U=>U.length<=4).map(U=>lower(U,16))),comp=min(comb(V,3).map(U=>lower(U,16))),six=min(comb(V,5).map(U=>lower(U,6))),seven=min(comb(V,5).map(U=>lower(U,7)));
    ck(small.n>0&&comp.n>0&&six.n>0);
    const hist=Array(17).fill(0);
    for(const U of comb(V,5)){const h=lower(U,0),arr=h.c.map(x=>x.c);let sums=[0],counts=[0];for(const x of arr){sums=sums.concat(sums.map(y=>y+x));counts=counts.concat(counts.map(y=>y+1))}for(let i=0;i<sums.length;i++)if(sums[i]<h.n)hist[counts[i]]++}
    const simp=x=>({value:rat(x.n,x.d),U:x.U,H:x.H});
    return {alphabet:a,small:simp(small),complement:simp(comp),six:simp(six),seven:simp(seven),target:simp(lower([7,13,17,19,23],6)),hist,total:hist.reduce((x,y)=>x+y,0)};
  }
  const even=evalA([7,11,12,17,19,23,28,31]),odd=evalA([7,11,13,17,19,23,28,31]);
  ck(even.six.value==="10729/650256"&&odd.seven.value==="583/176111"&&even.total===1367858&&odd.total===1675349);
  return {rank_input_sha256:"11bf8105d68bae766591b4eba605216a5f97da9eeef2bf96b4c7aaa3955cb229",plist,blocked_base_hist:hist,maskChecks,even,odd};
}
let raw=null; if(existsSync('split_rank_refined_receipt.json')) { const bytes=readFileSync('split_rank_refined_receipt.json'); if(createHash('sha256').update(bytes).digest('hex')!=='11bf8105d68bae766591b4eba605216a5f97da9eeef2bf96b4c7aaa3955cb229') throw Error('wrong rank receipt'); raw=JSON.parse(bytes).ranks; }
console.log(JSON.stringify(run(raw),null,2));
