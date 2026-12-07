import {readFileSync} from 'node:fs';

function independentSadd(c){
 const insist=(v,s)=>{if(!v)throw Error(s);};
 function root(n){if(n<0n)return null;let lo=0n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/2)+1);while(hi-lo>1n){const m=(lo+hi)/2n;if(m*m>n)hi=m;else lo=m;}return lo;}
 function square(n){const r=root(n);return r!==null&&r*r===n;}
 const spec=c.specialization,p=BigInt(spec.p),q=BigInt(spec.q),roots=[0n,p,q],points=spec.gens.map(r=>r.map(BigInt)),factorSets=[[3,4,5,6,7,8],[3,4,5,6,9,10,11],[3,7,8,9,10,11]],vals=c.vectors.values.map(BigInt);let products=0;
 for(const cols of factorSets){const full=[0,1,2,...cols];let all=[1n];for(const i of full)all=[...all,...all.map(x=>x*vals[i])];for(const v of all.slice(1)){insist(!square(v),'specialization square');products++;}}
 const powers=(a,k,p)=>{let u=1n;a=(a%p+p)%p;while(k){if(k%2n)u=u*a%p;a=a*a%p;k/=2n;}return u;};
 const support=c.selmer.support.map(BigInt);for(const a of [p,q,q-p]){let n=a;for(const l of support)while(!(n%l))n/=l;insist(n===1n,'global support');}
 const tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]],global=[-1n,...support],low=[],high=[];
 for(let i=0;i<global.length;i++){low[i]=0n;high[i]=0n;}
 for(const row of c.selmer.localWitnesses){
  const l=BigInt(row.p),dim=l===0n?1:l===2n?3:2;
  function local(u){if(l===0n)return u<0n?1:0;let e=0;while(u%l===0n){u/=l;e++;}if(l===2n){const k=Number((u%8n+8n)%8n);return (e%2)+2*({1:0,3:3,5:2,7:1}[k]);}return e%2+(powers(u,(l-1n)/2n,l)===1n?0:2);}
  let span=[0];for(const w of row.witness){let a,b;if(w[0]==='T'){[a,b]=tors[w[1]];}else{const[n,d]=w.map(BigInt),ns=roots.map(r=>n-r*d*d);insist(ns.every(v=>v!==0n)&&ns.map(local).reduce((x,y)=>x^y,0)===0,'local point');[a,b]=ns;}
   const v=local(a)+(local(b)<<dim);span=[...span,...span.map(s=>s^v)];
  }
  const expected=l===0n?2:l===2n?8:4;insist(new Set(span).size===expected&&span.length===expected,'full local image');
  const reduce=v=>Math.min(...span.map(s=>s^v));for(let a=0;a<2**(2*dim);a++)for(let b=0;b<2**(2*dim);b++)insist(reduce(a^b)===(reduce(a)^reduce(b)),'local coset normal form');
  for(let i=0;i<global.length;i++){const a=local(global[i]);low[i]=(low[i]<<6n)+BigInt(reduce(a));high[i]=(high[i]<<6n)+BigInt(reduce(a<<dim));}
 }
 function subsets(v){let a=[0n];for(const x of v)a=[...a,...a.map(z=>z^x)];return a;}
 const counts=new Map;for(const a of subsets(low))counts.set(a,(counts.get(a)||0)+1);let globalClasses=0;for(const b of subsets(high))globalClasses+=counts.get(b)||0;insist(globalClasses===32,'global Selmer image');
 const names=[...tors.slice(0,2),...points.map(([x,,d])=>[x,x-p*d*d])];for(let mask=1;mask<32;mask++){const u=[1n,1n];for(let i=0;i<5;i++)if(mask>>i&1){u[0]*=names[i][0];u[1]*=names[i][1];}insist(!u.every(square),'Kummer dependence');}
 const limits=[203718529n,2n],N=limits[0],d=limits[1],squareProduct=N*(N-p*d*d)*(N-q*d*d);insist(square(squareProduct),'minimum candidate');const K=2n**6n*3n**4n*37n**6n*73n**4n,nmax=BigInt(c.minimum.maxN),top=2n**35n*K*q*q,gap=(q-p)**2n;insist(nmax**3n*gap<=top&&(nmax+1n)**3n*gap>top,'numerator cap');let candidates=[],tried=0;
 for(let den=1n;q*den*den<=nmax;den++){const rhs=(q-p)*den*den;for(let u=1n;u*u<=rhs;u++)if(rhs%u===0n){tried++;const v=rhs/u;if((v-u)%2n)continue;const n=q*den*den+((v-u)/2n)**2n;if(n>nmax||!square(n))continue;let a=n,b=den;while(b)[a,b]=[b,a%b];if(a===1n)candidates.push([String(n),String(den)]);}}
 insist(JSON.stringify(candidates)===JSON.stringify(c.minimum.hits)&&tried===c.minimum.count,'independent divisor pairs');
 for(const[k,rows]of Object.entries(c.odd)){const l=BigInt(k),m=rows.map(row=>row.row.map(BigInt)),det=m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);insist(det%l!==0n,'odd determinant');}
 return {integerSquareClassProducts:products,firstHalfSize:2**global.length,secondHalfSize:2**global.length,globalSelmerClasses:globalClasses,independentDivisorPairs:tried};
}

const packet=JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(independentSadd(packet)));
