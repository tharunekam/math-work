function audit(){
let seed=17163727;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}, bit=i=>1<<i, units=n=>Array.from({length:n},(_,i)=>bit(i)); 
const parity=v=>{v^=v>>>16;v^=v>>>8;v^=v>>>4;return (0x6996>>>(v&15))&1};
const dot=(u,v)=>parity(u&v), swap=v=>((v&0x55555555)<<1)|((v&0xaaaaaaaa)>>>1), sp=(u,v)=>dot(swap(u),v);
const add=(a,b)=>a.map((v,i)=>v^b[i]), mv=(a,v)=>a.reduce((r,w,i)=>r|(dot(w,v)<<i),0), tr=(a,n)=>units(n).map(v=>mv(a,v)), mul=(a,b,n)=>tr(tr(b,n).map(v=>mv(a,v)),a.length);
const eye=units, rank=a=>basis(a).length, basis=a=>{let d=new Map(),r=[];for(let v of a){while(v){let i=31-Math.clz32(v);if(d.has(i))v^=d.get(i);else{d.set(i,v);r.push(v);break}}}return r};
const ker=(rows,n)=>{let a=rows.slice(),p=[],j=0;for(let i=0;i<n;i++){let k=a.findIndex((v,k)=>k>=j&&(v&bit(i)));if(k<0)continue;[a[j],a[k]]=[a[k],a[j]];for(let l=0;l<a.length;l++)if(l!==j&&(a[l]&bit(i)))a[l]^=a[j];p.push(i);j++}return units(n).filter((_,i)=>!p.includes(i)).map(v=>p.reduce((w,i,k)=>w|(dot(a[k],v)<<i),v))};
const combine=(b,v)=>b.reduce((r,w,i)=>r^((v&bit(i))?w:0),0);
const inter=(a,b,n)=>ker([...ker(a,n),...ker(b,n)],n);
const rect=(u,v,a,p=dot)=>u.map(w=>v.reduce((r,z,j)=>r|(p(w,mv(a,z))<<j),0));
const nondeg=b=>{let v=b.slice(),r=[];while(v.length){let i=-1,j=-1;outer:for(let a=0;a<v.length;a++)for(let b=a+1;b<v.length;b++)if(sp(v[a],v[b])){i=a;j=b;break outer}if(i<0)break;let u=v[i],w=v[j];r.push(u,w);v=v.filter((_,k)=>k!==i&&k!==j).map(z=>z^(sp(z,w)?u:0)^(sp(z,u)?w:0));}return r};
const assert=(b,msg)=>{if(!b)throw Error(msg)};
const zero=a=>a.every(v=>v===0);
const comm=(a,b,n)=>add(mul(a,b,n),mul(b,a,n));
const defect=(a,n)=>add(mul(a,a,n),a);
const alt=n=>{let a=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd(17)<8){a[i]^=bit(j);a[j]^=bit(i)}return a};
const symOp=b=>b.map((_,i)=>b[i^1]);
const rankTwo=n=>{let u=rnd(1<<n),v=rnd(1<<n);return symOp(units(n).map((_,i)=>((u&bit(i))?v:0)^((v&bit(i))?u:0)))};
const family=(a,dirs)=>Array.from({length:1<<dirs.length},(_,i)=>dirs.reduce((r,d,j)=>(i&bit(j))?add(r,d):r,a.slice()));
function coordinates(b,v){let d=new Map();b.forEach((z,i)=>{let w=bit(i);while(z){let j=31-Math.clz32(z);if(d.has(j)){let [a,c]=d.get(j);z^=a;w^=c}else{d.set(j,[z,w]);break}}});let w=0;while(v){let j=31-Math.clz32(v);assert(d.has(j),"coordinate outside span");let [a,c]=d.get(j);v^=a;w^=c}return w}
function round(a,n){let b=add(a,eye(n));for(let e=1;e<n;e*=2)b=mul(b,b,n);let k=ker(b,n),im=basis(tr(b,n)),all=[...k,...im];assert(all.length===n&&rank(all)===n,"Fitting decomposition");return tr(units(n).map(v=>combine(k,coordinates(all,v)&((1<<k.length)-1))),n)}
let counts={rectFamilies:0,rectSteps:0,rankDropChecks:0,families:0,roundingChecks:0,commutatorChecks:0,normalFormChecks:0,exactLeafChecks:0,crossChecks:0,dimensionChecks:0,parsevalChecks:0,nontrivialCompression:0,positiveLeaves:0,exactZeroDefect:0};
function rectCompress(f,n,m){let u=units(n),v=units(m),initial=f.reduce((r,a)=>r+rank(a),0);while(true){let fs=f.map(a=>rect(u,v,a)),m0=fs.map(a=>add(a,fs[0])).find(a=>!zero(a));if(!m0){let l=ker(tr(fs[0],v.length),u.length);u=l.map(w=>combine(u,w));break}
let r=rank(m0),ul=ker(tr(m0,v.length),u.length),vr=ker(m0,v.length);for(let a of fs){assert(rank(a)+rank(add(a,m0))>=2*rank(rect(ul,vr,a))+r,"rect rank drop");counts.rankDropChecks++}
u=ul.map(w=>combine(u,w));v=vr.map(w=>combine(v,w));counts.rectSteps++}
assert((n+m-u.length-v.length)*f.length<=4*initial,"rect codim");
assert(f.every(a=>zero(rect(u,v,a))),"rect zero");return [u,v]}
for(let t=0;t<350;t++){let n=1+rnd(7),m=1+rnd(7),d=1+rnd(4),gen=()=>Array.from({length:n},()=>rnd(1<<m));rectCompress(family(gen(),Array.from({length:d},gen)),n,m);counts.rectFamilies++}
for(let t=0;t<240;t++){
let n=2*(3+rnd(6)),s=1+rnd(3),d=s+(t%3===0?1:0),chars=Array.from({length:n/2},()=>rnd(1<<d)),projs=Array.from({length:d},(_,i)=>units(n).map((v,j)=>(chars[j>>1]&bit(i))?v:0)),dirs=projs.map((p,i)=>t%5===0?symOp(alt(n)):t%4===0?add(p,rankTwo(n)):p);
let a=t%5===0?symOp(alt(n)):t%4===1?add(projs[0],rankTwo(n)):projs[0];let fam=family(a,dirs),N=fam.length,ds=fam.map(f=>defect(f,n)),mus=ds.reduce((r,f)=>r+rank(f),0),es=dirs.slice(0,s),nu=es.map(e=>rank(defect(e,n))),qs=es.map(e=>round(e,n));
for(let i=0;i<s;i++){let q=qs[i],e=es[i];assert(zero(defect(q,n)),"projection");assert(q.every((_,j)=>units(n).every((w,k)=>sp(units(n)[j],mv(q,w))===sp(mv(q,units(n)[j]),w))),"selfadjoint Q");assert(rank(add(q,e))===nu[i],"round exact rank");counts.roundingChecks++}
let bad=[],B=nu.reduce((a,b)=>a+b,0)*N;
for(let i=0;i<s;i++){bad.push(...tr(add(es[i],qs[i]),n));let total=fam.reduce((r,f)=>r+rank(comm(f,es[i],n)),0);assert(total<=2*mus+N*nu[i],"first derivative commutator");counts.commutatorChecks++;
for(let j=0;j<i;j++){let c=comm(qs[i],qs[j],n),r=rank(c);assert(r*N<=4*mus+2*N*(nu[i]+nu[j]),"rounded commutator");bad.push(...tr(c,n));B+=4*mus+2*N*(nu[i]+nu[j]);counts.commutatorChecks++}}
let r0=basis(bad),R=basis(Array.from({length:1<<s},(_,mask)=>r0.map(v=>qs.reduce((w,q,i)=>(mask&bit(i))?mv(q,w):w,v))).flat());assert(R.length<=r0.length*(1<<s),"normal bound");for(let q of qs)assert(rank([...R,...R.map(v=>mv(q,v))])===R.length,"normal invariant");counts.normalFormChecks++;
let rp=ker(R.map(swap),n),leaves=[];for(let mask=0;mask<(1<<s);mask++){let b=rp;for(let i=0;i<s;i++)b=inter(b,ker((mask&bit(i))?add(qs[i],eye(n)):qs[i],n),n);leaves.push(nondeg(b))}
assert(leaves.flat().length>=n-2*R.length,"symplectic purification");let Z=leaves.flat(),c1=n-Z.length;assert(c1*N<=2*(1<<s)*B,"first budget");
for(let mask=0;mask<leaves.length;mask++)for(let v of leaves[mask])for(let i=0;i<s;i++){assert(mv(es[i],v)===((mask&bit(i))?v:0),"exact direction");counts.exactLeafChecks++}
let fin=leaves.map(b=>b.slice());for(let i=0;i<s;i++){for(let p=0;p<(1<<i);p++){let idx=[[],[]];for(let m=0;m<leaves.length;m++)if((m&((1<<i)-1))===p)idx[(m>>i)&1].push(m);let u=idx[0].flatMap(m=>leaves[m]),v=idx[1].flatMap(m=>leaves[m]);let f=fam.map(a=>rect(u,v,a,sp));assert(2*f.reduce((r,b)=>r+rank(b),0)<=2*mus+N*nu[i],"cross rank");let [ul,vr]=rectCompress(f,u.length,v.length);let U=ul.map(w=>combine(u,w)),W=vr.map(w=>combine(v,w));for(let m of idx[0])fin[m]=inter(fin[m],U,n);for(let m of idx[1])fin[m]=inter(fin[m],W,n);}}
fin=fin.map(nondeg);let z=fin.flat(),c=n-z.length;let b2=(1<<(s+2))*(s*mus+N*nu.reduce((a,b)=>a+b,0)/2);assert(c*N<=2*(1<<s)*B+b2,"total budget");
for(let i=0;i<fin.length;i++)for(let j=i+1;j<fin.length;j++)for(let a of fam){assert(zero(rect(fin[i],fin[j],a,sp)),"final cross zero");counts.crossChecks++}
let w=fin.map(b=>b.length),np=z.length,support=w.filter(v=>v>0).length,delta=0;for(let h=1;h<(1<<s);h++){let e=es.reduce((r,d,i)=>(h&bit(i))?add(r,d):r,Array(n).fill(0));let df=Math.abs(n-2*rank(e));delta=Math.max(delta,df);let wal=w.reduce((r,v,i)=>r+(parity(i&h)?-v:v),0);assert(Math.abs(wal)<=df+c,"imbalance");counts.parsevalChecks++}
let sumSq=w.reduce((r,v)=>r+v*v,0);assert((1<<s)*sumSq<=np*np+((1<<s)-1)*(delta+c)**2,"Parseval bound");assert(support*(np*np+((1<<s)-1)*(delta+c)**2)>=(1<<s)*np*np,"support bound");
counts.dimensionChecks++;if(c>0&&c<n)counts.nontrivialCompression++;counts.positiveLeaves+=support;if(mus===0)counts.exactZeroDefect++;counts.families++}
return counts
}
console.log(JSON.stringify(audit()));
