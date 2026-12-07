function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}

function primeCoupling(p){
 if(p<5||p%3!==2||721*35929*35208%p===0)return null;
 const mod=(n,t=p)=>(n%t+t)%t,n=p+1,inv=new Int32Array(p),cubeRoot=new Int32Array(p);
 inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-(Math.floor(p/i)*inv[p%i])%p;
 for(let x=0;x<p;x++)cubeRoot[x*x%p*x%p]=x;
 function add(A,B){if(!A)return B;if(!B)return A;const [x,y]=A,[u,v]=B;if(x===u&&mod(v+y)===0)return null;
 const s=x===u?mod(mod(3*x*x)*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]),z=mod(s*s-x-u);return [z,mod(s*(x-z)-y)];}
 function mult(P,n){let S=null;while(n){if(n%2)S=add(S,P);n=Math.floor(n/2);if(n)P=add(P,P);}return S;}
 const primes=[];let q=n;for(let i=2;i*i<=q;i++)if(q%i===0){primes.push(i);while(q%i===0)q/=i;}if(q>1)primes.push(q);
 let T=null;for(let u=0;u<p&&!T;u++){const v=cubeRoot[(u*u%p*u+1)%p],den=inv[mod(v-u)],P=[12*den%p,36*((v+u)%p)*den%p];if(primes.every(l=>mult(P,n/l)!==null))T=P;}
 if(!T||mult(T,n)!==null)throw Error("no primitive generator");
 const logs=new Int32Array(p);let P=T;for(let k=1;k<n;k++){const [x,y]=P,u=mod((y-36)*inv[(6*x)%p]);if(logs[u])throw Error("duplicate affine coordinate");logs[u]=k;P=add(P,T);}if(P!==null||logs.includes(0))throw Error("bad orbit");
 const ds=[721,35929,35208],den=ds.map(d=>inv[cubeRoot[d%p]]),old=[[2,15],[2,15],[9,16]],generators=old.map(([a,b],i)=>[logs[a*den[i]%p],logs[b*den[i]%p]]);
 const gcd=generators.map(([a,b])=>gcdNumber(gcdNumber(a,b),n)),ord=gcd.map(g=>n/g),abc=[[0,0,0]];
 for(let x=0;x<p;x++){const y=cubeRoot[(x*x%p*x+721)%p],row=den.map((u,i)=>logs[(i===2?y:x)*u%p]);if(row.every((v,i)=>v%gcd[i]===0))abc.push(row.map((v,i)=>v/gcd[i]));}
 return {p,ord,gens:generators.map(([a,b],i)=>[a/gcd[i],b/gcd[i]]),abc};
}

function joinedLifts(prevM,L,primeListChosen){
 const M=prevM*L,ds=[721,35929,35208],stages=[],constraints=[];
 const makeKey=(a,b,c,q)=>a+q[0]*(b+q[1]*c);
 for(const p of primeListChosen){const group=primeCoupling(p);if(!group)throw Error("bad selected prime");
  const q=group.ord.map(o=>gcdNumber(o,M)),support=new Set(),leftTo1=Array.from({length:q[0]},()=>new Set()),leftTo2=Array.from({length:q[0]},()=>new Set());
  for(const [a,b,c] of group.abc){const x=a%q[0],y=b%q[1],z=c%q[2];support.add(makeKey(x,y,z,q));leftTo1[x].add(y);leftTo2[x].add(z);}
  constraints.push({p,q,support,leftTo1,leftTo2,gen:group.gens});
 }
 const found=[];
 for(const [a0,b0] of (prevM===1?[[0,0]]:[[0,0],[1,0],[0,1]])){
  const choices=[];for(let a=0;a<L;a++)for(let b=0;b<L;b++)choices.push([a0+a*prevM,b0+b*prevM]);
  const C=constraints.map(t=>{
   const images=t.gen.map(([f,g],axis)=>Uint32Array.from(choices,([a,b])=>(a*f+b*g)%t.q[axis]));
   return {...t,images};
  });
  function joins(axis){const property=axis===1?"leftTo1":"leftTo2";
   const ranked=C.map(t=>{
    const bins=Array.from({length:t.q[axis]},()=>[]);t.images[axis].forEach((v,i)=>bins[v].push(i));
    const h=new Uint32Array(t.q[0]);for(let a=0;a<h.length;a++)for(const d of t[property][a])h[a]+=bins[d].length;
    let cost=0;for(const x of t.images[0])cost+=h[x];return {t,bins,cost};
   }).sort((x,y)=>x.cost-y.cost);
   const first=ranked[0];const rest=ranked.slice(1).map(r=>r.t);
   const allowed=Array.from({length:choices.length},()=>[]);
   for(let i=0;i<choices.length;i++){for(const q of first.t[property][first.t.images[0][i]])for(const j of first.bins[q]){
     if(rest.every(t=>t[property][t.images[0][i]].has(t.images[axis][j])))allowed[i].push(j);
   }}return {allowed,first:first.t.p,first_cost:first.cost,pairs:allowed.reduce((a,v)=>a+v.length,0)};
  }
  const xy=joins(1),xz=joins(2);let combos=0,ok=0;
  for(let i=0;i<choices.length;i++)for(const j of xy.allowed[i])for(const k of xz.allowed[i]){combos++;if(C.every(t=>t.support.has(makeKey(t.images[0][i],t.images[1][j],t.images[2][k],t.q)))){found.push([...choices[i],...choices[j],...choices[k]]);ok++;}}
  stages.push({base:[a0,b0],xy_initial_prime:xy.first,xz_initial_prime:xz.first,xy_initial_pairs:xy.first_cost,xz_initial_pairs:xz.first_cost,xy_pairs:xy.pairs,xz_pairs:xz.pairs,triples_tested:combos,accepted:ok});
 }
 const old=[[0,0,0,0,0,0],[1,0,1,0,1,0],[0,1,0,1,0,1]];for(const t of old)if(!found.some(z=>z.join()===t.join()))throw Error("missing control");
 return {base_modulus:prevM,factor:L,M,primes:primeListChosen,stages,found};
}

function verifyInputs(inputs){
 const expected=primeList(97);const got=inputs.filter(t=>t.base===5).map(t=>t.L);
 if(inputs.length!==26||inputs[0].base!==1||inputs[0].L!==5||expected.join()!==got.join())throw Error("incomplete lifting list");
 for(const {primes} of inputs)for(const p of primes){if(!Number.isSafeInteger(p)||p<5||p%3!==2||912056515272n%BigInt(p)===0n)throw Error("bad characteristic");for(let j=2;j*j<=p;j++)if(p%j===0)throw Error("composite field");}
}
const inputs=require('./inputs.json');verifyInputs(inputs);console.log(JSON.stringify(inputs.map(a=>joinedLifts(a.base,a.L,a.primes)),null,2));
