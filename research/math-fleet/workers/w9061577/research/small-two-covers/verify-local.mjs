import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {verifyCovariants} from '../fixed-sum-descent/covariants.mjs';

function chartCount(row,p,e) {
 const q=p**e;
 if(q>3000000 || !Number.isSafeInteger(2*q*q))throw Error('unsupported modulus');
 const Q=BigInt(q), J=BigInt(row.j);
 const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
 const mod=v=>Number((v%Q+Q)%Q);
 const o=verifyCovariants(8782,row.j,row.F),G=o.G.map(BigInt);
 const k0=6n*J*BigInt(o.B),d=G.reduce(gcd,k0),k=mod(k0/d);
 const F=row.F.map(s=>mod(BigInt(s))), g=G.map(t=>mod(t/d));
 const squares=new Uint8Array(q), rhs=new Uint8Array(q);
 const six=mod(6n*J), A=mod(210768n-2n*J**3n+2n*J);
 for(let t=0;t<q;t++){
   const t2=t*t%q;
   squares[t2]=1;
   if(p!==2 || (t+row.j)%2!==0)rhs[six*t2%q]=1;
 }
 const possible=Array.from({length:e+1},(_,i)=>new Uint8Array(p**i));let allowedZ=0;
 for(let z=0;z<q;z++){
   const z3=(z*z%q)*z%q;
   if((p!==2 || z%2===1)&&rhs[(A-z3+z+q)%q]){
     allowedZ++;
     for(let i=0;i<=e;i++)possible[i][z%possible[i].length]=1;
   }
 }
 function inverse(a,n){
   let x=0,y=1,r=n,s=a%n;
   while(s){const t=Math.floor(r/s);[r,s]=[s,r%s];[x,y]=[y,x-t*y];}
   if(r!==1)throw Error('nonunit');
   return (x%n+n)%n;
 }
 let charts=0,squareCharts=0,admissible=0;
 for(let rev=0;rev<=1;rev++){
   const f=rev?[...F].reverse():F,h=rev?[...g].reverse():g;
   for(let x=0;x<q;x+=rev?p:1){
     charts++;
     const v=f.reduce((a,b)=>(a*x+b)%q,0);
     if(!squares[v])continue;
     squareCharts++;
     let n=h.reduce((a,b)=>(a*x+b)%q,0),coef=k*v%q,deg=e;
     while(deg>0 && coef%p===0){
       if(n%p!==0)break;
       coef/=p;n/=p;deg--;
     }
     if(deg>0 && coef%p===0)continue;
     const m=p**deg,z=m===1?0:((m-n%m)*inverse(coef,m))%m;
     if(possible[deg][z])admissible++;
   }
 }
 return{j:row.j,id:row.id,p,e,q,charts,squareCharts,allowedZ,admissible};
}

const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const forms=file('forms.json'),cert=file('local-classes.json');
const id=(j,i)=>j+'/'+i;
const lookup=new Map(forms.map(r=>[id(r.j,r.id),r]));
const done=new Set();
for(const expected of cert.checks){
 const {j,id:i,p,e}=expected,k=id(j,i),row=lookup.get(k);
 for(let d=2;d*d<=p;d++)assert(p%d!==0);
 assert(Number.isSafeInteger(p)&&p>=2&&Number.isSafeInteger(e)&&e>=1);
 assert(row&&!done.has(k)); done.add(k);
 const actual=chartCount(row,p,e);assert.equal(actual.admissible,0);
 assert.deepEqual(actual,expected);
}
const js=[...new Set(forms.map(r=>r.j))].sort((a,b)=>a-b);
const full=js.filter(j=>forms.filter(r=>r.j===j).every(r=>done.has(id(j,r.id))));
assert.equal(forms.length,cert.forms);assert.equal(done.size,cert.closedClasses);
assert.deepEqual(full,cert.fullNonneutralFibers);
assert.deepEqual(forms.filter(r=>!done.has(id(r.j,r.id))).map(r=>[r.j,r.id]),cert.survivingClasses);
console.log(JSON.stringify({forms:forms.length,closed:done.size,remaining:forms.length-done.size,full}));
