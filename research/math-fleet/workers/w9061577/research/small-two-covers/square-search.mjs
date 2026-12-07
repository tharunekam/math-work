import {readFileSync} from 'node:fs';
import {verifyCovariants} from '../fixed-sum-descent/covariants.mjs';

function squareSearch(row,bound){
 const F=row.F.map(BigInt), hits=[];
 const abs=x=>x<0n?-x:x, gcd=(x,y)=>y?gcd(y,x%y):abs(x);
 const value=(f,s,t)=>f.reduce((a,c,i)=>a+c*s**BigInt(4-i)*t**BigInt(i),0n);
 const sqrt=n=>{if(n===0n)return 0n;let k=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const l=(k+n/k)/2n;if(l>=k)return k;k=l;}};
 let candidates=0;
 function test(si,ti){
   const s=BigInt(si),t=BigInt(ti);
   if(gcd(s,t)!==1n)return;
   const v=value(F,s,t);candidates++;
   if(v<=0n)return;
   const w=sqrt(v);
   if(w*w!==v)return;
   const {G,B}=verifyCovariants(8782,row.j,F);
   const j=BigInt(row.j),a=-36n*j*j,b=216n*j**3n*(210768n-2n*j**3n+2n*j);
   const num=value(G.map(BigInt),s,t),den=BigInt(B)*v;
   const n=(num**3n+a*num*den**2n+b*den**3n)*den;
   if(n<0n)throw Error('negative image');
   const Y=sqrt(n);if(Y*Y!==n)throw Error('incorrect image');
   const reduce=(n,d)=>{const g=gcd(n,d);return[n/g,d/g].map(String);};
   hits.push({s:si,t:ti,w:String(w),X:reduce(num,den),Y:reduce(Y,den*den)});
 }
 const tables=[];
 for(const p of [64,27,5,7,11,13,17,19,23,29,31,37,41,43]){
   const f=F.map(x=>Number((x%BigInt(p)+BigInt(p))%BigInt(p)));
   const sq=Array(p).fill(false);for(let x=0;x<p;x++)sq[x*x%p]=true;
   const flags=new Uint8Array(p*p);
   for(let t=0;t<p;t++)for(let s=0;s<p;s++){
     const v=f.reduce((a,c,i)=>a+c*s**(4-i)*t**i,0);
     flags[t*p+s]=sq[v%p]?1:0;
   }
   tables.push({p,flags,ratio:flags.reduce((a,b)=>a+b,0)/(p*p)});
 }
 tables.sort((a,b)=>a.ratio-b.ratio);
 const primary=tables.shift();
 test(1,0);
 for(let t=1;t<=bound;t++){
    const tt=t%primary.p;
    const secondary=tables.map(({p,flags})=>({p,off:t%p*p,flags}));
    for(let ss=0;ss<primary.p;ss++){
      if(!primary.flags[primary.p*tt+ss])continue;
      const start=-bound+(ss+bound)%primary.p;
      outer:for(let s=start;s<=bound;s+=primary.p){
        for(const {p,off,flags} of secondary){if(!flags[off+(s%p+p)%p])continue outer;}
        test(s,t);
      }
    }
 }
 return {...row,bound,candidates,hits};
}

const bound=Number(process.argv[2]??4096);
if(!Number.isSafeInteger(bound)||bound<1||bound>2147483647)throw Error('invalid height');
const forms=JSON.parse(readFileSync(new URL('./forms.json',import.meta.url),'utf8'));
const rows=forms.map(f=>{
  const r=squareSearch(f,bound);
  return {j:r.j,id:r.id,candidates:r.candidates,points:r.hits};
});
console.log(JSON.stringify({height:bound,forms:rows.length,
 found:rows.reduce((n,r)=>n+r.points.length,0),
 squareTests:rows.reduce((n,r)=>n+r.candidates,0),rows},null,2));
