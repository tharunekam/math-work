// Exact convex deficit-region and segment census for the original 524 centers.
import {readFileSync} from 'node:fs';
const src=readFileSync(process.argv[2],'utf8'),c=JSON.parse(readFileSync(process.argv[3],'utf8'));
const rows=src.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3).map(s=>s.match(/\d+/g).map(BigInt));
const K=1000000n,N=rows.length;
if(N!==524||c.denominator!==Number(K)||c.rows.length!==N)throw Error("shape");
let counts={ball:0,sum:0,either:0,left:0,right:0};const mask=()=>Array.from({length:N},()=>0n),B=mask(),D=mask(),U=mask(),V=mask();
for(let i=0;i<N;i++){let [n,...t]=rows[i],r=c.rows[i];if(t.length!==32||n!==BigInt(r.n)||r.index!==i||r.radiusUnits!==2*(r.left.deficitUnits+r.right.deficitUnits))throw Error("row");
for(let j=0;j<N;j++){let [m,...z]=rows[j];let d1=0n,d2=0n,l1=0n;
for(let k=0;k<16;k++){let w=(z[k]+z[k+16])*n;let a=t[k]*m-w,b=t[k+16]*m-w,h=(t[k]+t[k+16])*m-w;d1+=a>0n?a:0n;d2+=b>0n?b:0n;l1+=h>0n?h:-h}
let den=n*m,L=l1*K<=BigInt(r.radiusUnits)*den,S=(d1+d2)*K<=BigInt(r.left.deficitUnits+r.right.deficitUnits)*den,P=r.left.usable&&d1*K<=BigInt(r.left.deficitUnits)*den,Q=r.right.usable&&d2*K<=BigInt(r.right.deficitUnits)*den;
if((L&&!S)||(S&&!(P||Q)))throw Error("nesting");let bit=1n<<BigInt(i);
if(L){counts.ball++;B[j]|=bit}if(S){counts.sum++;D[j]|=bit}if(P){counts.left++;U[j]|=bit}if(Q){counts.right++;V[j]|=bit}if(P||Q)counts.either++;
}}
let seg={ball:0,sum:0,sameHalf:0,combined:0};for(let j=0;j<N;j++)for(let k=0;k<j;k++){let b=!!(B[j]&B[k]),d=!!(D[j]&D[k]),h=!!((U[j]&U[k])|(V[j]&V[k]));if(b)seg.ball++;if(d)seg.sum++;if(h)seg.sameHalf++;if(d||h)seg.combined++}
function gcd(a,b){return b?gcd(b,a%b):a}
let distinct=new Set(rows.map(([n,...t])=>{let p=t.slice(0,16).map((x,k)=>x+t[k+16]);let g=p.reduce(gcd,n);return [n/g,...p.map(x=>x/g)].join(",")})).size;
console.log(JSON.stringify({N,distinct,counts,seg,totalSegments:N*(N-1)/2},null,2));
