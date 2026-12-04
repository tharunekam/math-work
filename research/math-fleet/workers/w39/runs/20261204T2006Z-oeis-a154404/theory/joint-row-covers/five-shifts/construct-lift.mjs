// Reconstruct two exact five-shift certificates from the archived partial assignments.
// node construct-lift.mjs partial.json positive.json zero-plus-four.json
// partial.json is blob 20f620c544f748aa5f32d4eb2dd56639c4e10f15.
// For k in the specified order use rank d|5040k with d/gcd(d,5040)=k.
// Construct the primitive Fibonacci factor by the Mobius product over F_{d/e},
// stripping primes dividing d. Each retained whole integer has its own CRT residue.
// The verifier independently proves pairwise coprimality and the actual Fibonacci
// period of every selected factor; it does not require primality or a primitive
// divisor theorem. The strict Z/CRT and prime-equality check is in verify-lift.mjs.
// Once an index j (with offset c) is selected, require a divisor for every one of
// the k indices j+10080h. All other cells of the same shift in those same index
// congruence classes benefit at no additional cost. The seeded choice optimizes
// this shared coverage within each group. Results are not optimality claims.
import {readFileSync,writeFileSync} from "node:fs";
function arith(){
 function fib(n){let a=0n,b=1n;for(const c of n.toString(2)){const h=a*((b<<1n)-a),i=a*a+b*b;if(c==="0"){a=h;b=i;}else{a=i;b=h+i;}}return [a,b];}
 function primes(n){const a=[];for(let i=2;i*i<=n;i++)if(!(n%i)){a.push(i);while(!(n%i))n/=i;}if(n>1)a.push(n);return a;}
 function divisors(n){const a=[];for(let i=1;i*i<=n;i++)if(!(n%i)){a.push(i);if(i*i!==n)a.push(n/i);}return a.sort((a,b)=>a-b);}
 function gcdn(n,m){while(m)[n,m]=[m,n%m];return n;}
 function prim(d){let pos=1n,neg=1n;const ps=primes(d);for(let mask=0;mask<(1<<ps.length);mask++){let e=d,n=0;for(let i=0;i<ps.length;i++)if(mask>>i&1){e/=ps[i];n++;}const f=fib(e)[0];if(n%2)neg*=f;else pos*=f;}if(pos%neg)throw Error("Nonintegral primitive part");let x=pos/neg;for(const p0 of ps){const p=BigInt(p0);while(x%p===0n)x/=p;}return x;}
 return {fib,divisors,primes,gcdn,prim};
}
function fastFibMod(n,m){let a=0n,b=1n;for(const bit of n.toString(2)){const h=a*((b<<1n)-a)%m,i=(a*a+b*b)%m;if(bit==='0'){a=h<0n?h+m:h;b=i;}else{a=i;b=(h+i)%m;if(b<0n)b+=m;}}return[a,b];}
function reconstructBase(pool,record,parity,shifts){
 const period=10080,base={residues:pool.map(q=>[q,record[q]]),parity,period,shifts};const counts=shifts.map(()=>new Uint8Array(period));
 for(const [q0,r0]of base.residues){const q=BigInt(q0),r=BigInt(r0),w=shifts.map(c=>(r-BigInt(c)%q+q)%q);let a=0n,b=1n;for(let j=0;j<period;j++){for(let i=0;i<shifts.length;i++)if(a===w[i])counts[i][j]=1;[a,b]=[b,(a+b)%q];}}
 const holes=[];for(let j=0;j<period;j++)for(let i=0;i<shifts.length;i++)if(!counts[i][j]&&(Number(j%3!==0)+shifts[i]%2+parity)%2===1)holes.push([j,shifts[i]]);
 return {holes,base};
}
function groupCover(current,k,ds,seed=0){
 const P=10080,n=current.length*k;
 const cells=current.flatMap(([j,c])=>Array.from({length:k},(_,h)=>[j+P*h,c]));
 const vars=ds.map(d=>{
  const t=d*(d%2?4:2),buckets=new Map(),which=[];
  for(let i=0;i<n;i++){const [u,c]=cells[i],key=(u%t)*100+c;let a=buckets.get(key);if(!a){a=[];buckets.set(key,a);}a.push(i);which.push(a);}
  return {d,t,which};
 });
 const used=new Uint8Array(vars.length),covered=new Uint8Array(n),left=new Int32Array(current.length);left.fill(k);
 const assignments=[];let remain=n;
 let state=seed|0;function rnd(){state=(Math.imul(1664525,state)+1013904223)|0;return (state>>>0)/4294967296;}
 while(remain>0){
  let anchor=-1,ascore=-1;
  const available=used.reduce((a,v)=>a+!v,0);if(!available)break;
  for(let i=0;i<current.length;i++)if(left[i]>0&&left[i]<=available){
    let shared=0;for(let h=0;h<k;h++)if(!covered[i*k+h]){
     let best=0;for(let j=0;j<vars.length;j++)if(!used[j])best=Math.max(best,vars[j].which[i*k+h].length);shared+=best;
    }
    const score=(1+.25*rnd())*(.5+shared/left[i])/left[i]**2;if(score>ascore){ascore=score;anchor=i;}
  }
  if(anchor<0)break;
  while(left[anchor]){
   let best=-1,choice=-1,selected=null;
   for(let h=0;h<k;h++){const idx=anchor*k+h;if(covered[idx])continue;
    for(let j=0;j<vars.length;j++)if(!used[j]){
     const group=vars[j].which[idx];let benefit=0;for(const i of group)if(!covered[i])benefit+=1+2/(left[Math.floor(i/k)]||1);
     const sc=benefit*(1+0.002*rnd())/(1+1e-7*vars[j].d);if(sc>best){best=sc;choice=j;selected=[h,group];}
    }
   }
   if(choice<0)break;
   used[choice]=1;const [h,group]=selected;
   assignments.push([vars[choice].d,current[anchor][0]+P*h,current[anchor][1]]);
   for(const i of group)if(!covered[i]){covered[i]=1;left[Math.floor(i/k)]--;remain--;}
  }
 }
 const closed=current.filter((_,i)=>!left[i]);return {k,assignments,closed,rest:current.filter((_,i)=>left[i]>0)};
}
function buildCertificate(base,path,A,fibMod){return {base,groups:path.map(g=>({k:g.k,closed:g.closed,moduli:g.assignments.map(([d,index,shift])=>{const q=A.prim(d);if(q<=1n)throw Error("No primitive component at "+d);return {rank:d,index,shift,modulus:String(q),residue:String((fibMod(index,q)[0]+BigInt(shift))%q)};})}))};}
const partials=JSON.parse(readFileSync(process.argv[2],"utf8"));
const A=arith();
for(const [name,out] of [["1,2,5,14,42",process.argv[3]],["0,1,2,5,14",process.argv[4]]]){
 const original=partials.find(x=>x.certificate.parity===1&&String(x.certificate.shifts)===name).certificate;
 const {holes,base}=reconstructBase(original.residues.map(z=>z[0]),Object.fromEntries(original.residues),1,original.shifts);
 let rem=holes;const path=[];
 for(const k of [2,3,4,5,7,8,9,11,13]){
  const ranks=A.divisors(5040*k).filter(d=>d/A.gcdn(d,5040)===k);
  const result=groupCover(rem,k,ranks,72863);path.push(result);rem=result.rest;
  if(!rem.length)break;
 }
 if(rem.length)throw Error("Unclosed cells "+rem.length);
 const orderedBase=name==="1,2,5,14,42" ? {parity:base.parity,period:base.period,shifts:base.shifts,residues:base.residues} : base;
 const cert=buildCertificate(orderedBase,path,A,fastFibMod);
 writeFileSync(out,JSON.stringify(cert,null,2)+"\n");
}
