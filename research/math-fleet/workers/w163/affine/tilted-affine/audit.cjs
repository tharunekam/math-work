function audit(){
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
const par=x=>pop(x)&1;
const xor=(a,b)=>a.map((v,i)=>v^b[i]);
const zero=n=>Array(n).fill(0), id=n=>Array.from({length:n},(_,i)=>1<<i);
const eq=(a,b)=>a.every((v,i)=>v===b[i]);
const mul=(a,b)=>a.map(row=>b.reduce((s,v,i)=>s^(((row>>i)&1)?v:0),0));
const mv=(a,v)=>a.reduce((s,r,i)=>s|(par(r&v)<<i),0);
const rank=(a,n)=>{let rows=a.slice(),j=0;for(let i=0;i<n;i++){let k=rows.findIndex((r,k)=>k>=j&&((r>>i)&1));if(k<0)continue;[rows[j],rows[k]]=[rows[k],rows[j]];for(let l=j+1;l<rows.length;l++)if((rows[l]>>i)&1)rows[l]^=rows[j];j++}return j};
const sym=n=>Array.from({length:n},(_,i)=>1<<((i+n/2)%n));
const form=(n,x,y)=>par(x&mv(sym(n),y));
const isAlt=a=>a.every((r,i)=>!(r&(1<<i))&&a.every((s,j)=>((r>>j)&1)===((s>>i)&1)));
const isProj=a=>eq(mul(a,a),a);
const def=a=>xor(mul(a,a),a);
const key=a=>a.join(",");
const span=(s,v)=>s.includes(v)?s:[...s,...s.map(x=>x^v)].sort((a,b)=>a-b);
const subspaces=n=>{let levels=[[[0]]];for(let k=1;k<=n;k++){let map=new Map;for(let s of levels[k-1])for(let v=1;v<1<<n;v++){if(!s.includes(v)){let t=span(s,v);map.set(key(t),t)}}levels.push([...map.values()])}return levels};
const invariant=(s,a)=>s.every(v=>s.includes(mv(a,v)));
const iso=(n,s)=>s.every(v=>s.every(w=>!form(n,v,w)));
const aff=(p,ds)=>ds.reduce((l,d)=>[...l,...l.map(a=>xor(a,d))],[p]);
const assert=(b,msg)=>{if(!b)throw Error(msg)};
const alts=n=>{let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let a=zero(n);a[i]=1<<j;a[j]=1<<i;es.push(a)}return es};
const encode=a=>a.reduce((s,r,i)=>s|(r<<(i*a.length)),0);
const decode=(n,k)=>Array.from({length:n},(_,i)=>(k>>(i*n))&((1<<n)-1));
let seed=912631;const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n};
const randomAlt=n=>alts(n).reduce((a,e)=>rnd(2)?xor(a,e):a,zero(n));
const counts={rankDefect:0,affineFlats:0,noncommutingFlats:0,nonIdempotentDirections:0,nonScalarSquareDirections:0,affineDimensions:{},randomExact:0,randomApprox:0,errorIsotropic:0,nonzeroIsotropicError:0,nontrivialErrorBound:0,arbitraryFamilyObstruction:false};
const L={};for(let n of [4,6])L[n]=subspaces(n).map(level=>level.filter(s=>iso(n,s)));
const all=aff(zero(4),alts(4)).map(a=>mul(sym(4),a));
const projections=all.filter(isProj);
for(let a of all){assert(isAlt(mul(sym(4),a)),"alternating");assert(rank(a,4)+rank(xor(a,id(4)),4)-4===rank(def(a),4),"defect");counts.rankDefect++}
let flat=new Map(projections.map(a=>[String(encode(a)),[encode(a)]])), projSet=new Set(projections.map(encode));
for(let d=0;flat.size;d++){
 let next=new Map;
 for(let vals of flat.values()){
  let fam=vals.map(k=>decode(4,k));let p=fam[0], ds=fam.map(a=>xor(a,p));
  assert(L[4][2].some(s=>fam.every(a=>invariant(s,a))),"uniform exact");
  counts.affineFlats++;counts.affineDimensions[d]=(counts.affineDimensions[d]??0)+1;
  if(ds.some(e=>!eq(mul(p,e),mul(e,p))))counts.noncommutingFlats++;
  if(ds.some(e=>!isProj(e)))counts.nonIdempotentDirections++;
  if(ds.some(e=>{let z=mul(e,e);return !eq(z,zero(4))&&!eq(z,id(4))}))counts.nonScalarSquareDirections++;
  for(let i=0;i<ds.length;i++)for(let j=0;j<ds.length;j++)assert(eq(mul(ds[i],ds[j]),mul(ds[j],ds[i])),"direction commute");
  for(let v of projSet){if(vals.includes(v))continue;let delta=v^vals[0],other=vals.map(x=>x^delta);if(other.every(x=>projSet.has(x))){let t=[...vals,...other].sort((a,b)=>a-b);next.set(key(t),t)}}
 }
 flat=next;
}
counts.arbitraryFamilyObstruction=!L[4][2].some(s=>projections.every(a=>invariant(s,a)));assert(counts.arbitraryFamilyObstruction,"affine hypothesis needed");
function check(n,p,ds,exact){
 let fam=aff(p,ds), generators=[p,...ds], u=[0];
 for(let a of fam){let f=def(a);assert(rank(a,n)+rank(xor(a,id(n)),n)-n===rank(f,n),"defect");counts.rankDefect++;for(let i=0;i<n;i++)u=span(u,mv(f,1<<i))}
 let small=[p,...ds.map(d=>xor(p,d))];for(let i=0;i<ds.length;i++)for(let j=0;j<i;j++)small.push(xor(xor(p,ds[i]),ds[j]));
 let v=[0];for(let a of small){let f=def(a);for(let i=0;i<n;i++)v=span(v,mv(f,1<<i))}
 assert(eq(u,v),"degree two defect images");
 while(true){let old=u.length;for(let a of generators)for(let x of u.slice())u=span(u,mv(a,x));if(u.length===old)break}
 let t=Math.log2(u.length), s=Math.log2(u.filter(x=>u.every(y=>!form(n,x,y))).length), target=n/2-(t-s)/2;
 assert(Number.isInteger(target)&&target>=0,"target");
 assert(L[n][target].some(w=>w.every(x=>u.every(y=>!form(n,x,y)))&&generators.every(a=>invariant(w,a))),"error module restriction");
 if(exact){assert(t===0,"constructed exact");counts.randomExact++}else{counts.randomApprox++;if(t===s)counts.errorIsotropic++;if(t>0&&t===s)counts.nonzeroIsotropicError++;if(t>s&&target>0)counts.nontrivialErrorBound++}
}
for(let z=0;z<240;z++){
 let n=6,q=3, bits=Array.from({length:q},()=>rnd(2)), p=bits.concat(bits).map((v,i)=>v<<i);
 let ds=[];for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)if(bits[i]!==bits[j]){let d=zero(n);d[i]=1<<(j+q);d[j]=1<<(i+q);ds.push(d)}
 let chosen=Array.from({length:1+rnd(4)},()=>ds.reduce((a,d)=>rnd(2)?xor(a,d):a,zero(n)));
 check(n,p,chosen,true);
}
for(let z=0;z<240;z++){let n=4;check(n,mul(sym(n),randomAlt(n)),Array.from({length:1+rnd(3)},()=>mul(sym(n),randomAlt(n))),false)}
// Block direct sums of a 4-dimensional random part and a clean hyperbolic plane.
for(let z=0;z<100;z++){let embed=a=>{let b=zero(6);let map=[0,1,3,4];for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(a[i]&(1<<j))b[map[i]]|=1<<map[j];return b};let p=embed(mul(sym(4),randomAlt(4)));if(rnd(2)){p[2]=1<<2;p[5]=1<<5}check(6,p,[embed(mul(sym(4),randomAlt(4)))],false)}
// Nonzero isotropic defect module: P=0, D a pure upper-cross alternating square-zero operator.
for(let z=0;z<30;z++){let d=zero(6);d[0]=1<<4;d[1]=1<<3;check(6,zero(6),[d],false)}
assert(counts.noncommutingFlats>0&&counts.nonIdempotentDirections>0&&counts.nonzeroIsotropicError>0,"nontrivial regimes");
return counts;
}
console.log(JSON.stringify(audit()));
