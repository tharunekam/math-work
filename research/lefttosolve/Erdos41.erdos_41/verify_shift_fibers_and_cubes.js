function primeTables(p,d) {
  const size=p**d;
  for(let code=1;code<size;code++) {
    if(code%p===0) continue;
    let tmp=code; const f=[];
    for(let k=0;k<d;k++){f.push(tmp%p);tmp=Math.floor(tmp/p);}
    let x=1; const seq=[];
    do {
      seq.push(x);
      const top=Math.floor(x/p**(d-1)); let v=0,old=x;
      for(let k=0;k<d;k++) {
        const prev=k===0?0:old%p;
        if(k>0) old=Math.floor(old/p);
        v+=((prev-top*f[k])%p+p)%p*p**k;
      }
      x=v;
    } while(x!==1);
    if(seq.length===size-1) return [seq,new Map(seq.map((x,i)=>[x,i]))];
  }
  throw Error('primitive polynomial');
}

function invariant(v, msg) {if(!v) throw Error(msg);}
function isB3(arr, plus) {
  const seen=new Set();
  for(let i=0;i<arr.length;i++) for(let j=i;j<arr.length;j++) {
    for(let k=j;k<arr.length;k++) {
      const sum=plus(plus(arr[i],arr[j]),arr[k]); if(seen.has(sum)) return false; seen.add(sum);
    }
  }
  return true;
}
// Counts ordered cubes with each direction nonzero. Degenerate diagonals are allowed.
function cubeCount(fiber,minus) {
  const diff=new Map(); for(const x of fiber) for(const y of fiber) if(x!==y) {
    const h=minus(x,y);diff.set(h,(diff.get(h)||0)+1);
  }
  let n=0;for(const m of diff.values()) n+=m*(m-1); return n;
}
function cyclic(p,s,projective) {
  const q=p**s, degree=projective?4:3, d=degree*s, [exp,log]=primeTables(p,d);
  const order=q**degree-1, scale=order/(q-1), M=projective?scale:order;
  function fieldAdd(x,y) {
    if(p===2) return x^y;let z=0;
    for(let j=0;j<d;j++) {z+=((x%p+y%p)%p)*p**j;x=Math.floor(x/p);y=Math.floor(y/p);}return z;
  }
  const base=[0,...Array.from({length:q-1},(_,i)=>exp[scale*i])];
  const A=base.map(x=>log.get(fieldAdd(exp[1],x))%M);if(projective) A.push(0);
  const add=(x,y)=>(x+y)%M, sub=(x,y)=>(x-y+M)%M;
  const S=new Set(); for(const x of A) for(const y of A) S.add(add(x,y));
  invariant(isB3(A,add),'original cloud');
  let coset=null,cubes=0;const gap=q*q+1;
  for(let h=1;h<M;h++) {
    const fiber=[...S].filter(x=>S.has(sub(x,h))), count=cubeCount(fiber,sub);cubes+=count;
    if(!projective || h%gap!==0) {invariant(isB3(fiber,add)&&count===0,'non-subfield fiber'); continue;}
    for(const x of fiber) {if(coset===null) coset=x%gap;invariant(coset===x%gap,'single subfield coset');}
  }
  if(!projective) return {model:'affine Bose',q,cubes};
  const size=[...S].filter(x=>x%gap===coset).length;
  invariant(p===2?size===(q+2)/2:[(q+1)/2,(q+3)/2].includes(size),'split-pencil size');
  return {model:'projective Singer',q,cubes,subfieldSize:size};
}
function moments(p) {
  const p2=p*p,M=p2*p;
  const op=(x,y,sign)=>((x%p+sign*(y%p)+p)%p)+p*((Math.floor(x/p)%p+sign*(Math.floor(y/p)%p)+p)%p)
    +p2*((Math.floor(x/p2)+sign*Math.floor(y/p2)+p)%p);
  const add=(x,y)=>op(x,y,1), sub=(x,y)=>op(x,y,-1);
  const A=Array.from({length:p},(_,i)=>i+p*(i*i%p)+p2*(i**3%p));
  const S=new Set(); for(const x of A) for(const y of A) S.add(add(x,y));
  invariant(isB3(A,add),'moment cloud');
  let cubes=0;
  for(let h=1;h<M;h++) {
    const fiber=[...S].filter(x=>S.has(sub(x,h))), count=cubeCount(fiber,sub);cubes+=count;
    if(h%p) {invariant(isB3(fiber,add)&&count===0,'transverse fiber');continue;}
    if(h%p2===0) {invariant(fiber.length===0,'vertical fiber');continue;}
    invariant(new Set(fiber.map(x=>x%p)).size<=1,'horizontal fiber');
  }
  const squares=new Set(A.map((_,x)=>x*x%p));let squareCubes=0;
  for(let h=1;h<p;h++) squareCubes+=cubeCount([...squares].filter(x=>squares.has((x-h+p)%p)),(x,y)=>(x-y+p)%p);
  invariant(cubes===p*squareCubes,'quadratic line cube count'); return {model:'moment',p,cubes};
}
const results=[...[5,7,11,13,17].map(moments),
  ...[false,true].flatMap(proj=>[[2,1],[2,2],[2,3],[3,1],[5,1],[7,1],[11,1]].map(([p,s])=>cyclic(p,s,proj)))];
console.log(JSON.stringify(results,null,2));
