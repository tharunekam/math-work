'use strict'
// node verify.cjs
const fs=require('node:fs'),path=require('node:path')
const record=JSON.parse(fs.readFileSync(path.join(__dirname,'record136.json'),'utf8'))
const D=1000n,S=10n**18n,nmax=5200
const abs=x=>x<0n?-x:x
const up=(x,y)=>(x+y-1n)/y
const upmul=(x,y)=>up(x*y,S)
function floorSqrt(a){if(a<2n)return a;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const y=(x+a/x)>>1n;if(y>=x)return x;x=y}}
const hypotLo=(x,y,q)=>floorSqrt((x*x+y*y)*S*S/(q*q))
const hypotHi=(x,y,q)=>hypotLo(x,y,q)+1n
function bin(n,k){let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r}
function parityBlock(){
 const L=10080,s=Array(L).fill(0);s[0]=1
 for(let k=1;k<=9;k++)for(let n=k;n<L;n++)s[n]^=s[n-k]
 const D=[1];for(let k=1;k<=9;k++){const last=D.length;D.length=last+k;D.fill(0,last);for(let j=last-1;j>=0;j--)D[j+k]^=D[j]}
 for(let n=0;n<L+D.length;n++){let b=0;for(let j=0;j<D.length;j++)if(n-j>=0&&n-j<L)b^=D[j]*s[n-j];if(b!==Number(n===0||n===L))throw Error('parity numerator')}
 if(s.reduce((a,b)=>a+b,0)!==4860)throw Error('support count')
 return s
}
const s=parityBlock(),A=Array(nmax+1).fill(0n);A[0]=1n
for(let k=1;k<=9;k++)for(let n=k;n<=nmax;n++)A[n]+=A[n-k]
function prefixCoins(rows,N){
 let v=Array(N+1).fill(0n);v[0]=1n
 rows.forEach((w,i)=>{const k=i+1,old=v;v=old.slice();for(let j=1;j<=w.length&&j*k<=N;j++)for(let t=0;t+j*k<=N;t++)v[t+j*k]+=old[t]*(w[j-1]==='+'?1n:-1n)})
 return v
}
const wc=prefixCoins(record.rows,136);if(wc.some(n=>abs(n)>1n)||record.rows[8]!=='-+-++--++-+-++-')throw Error('original finite witness')
const cases=[
 ['-+-++--++--+',-174,744,28,2,8,-6],['-+-++--++-++',-187,740,24,2,8,-7],
 ['-+-++--++----',-183,751,24,2,8,-6],['-+-++--++-+--',-196,744,20,2,8,-7],
 ['-+-++--++---+-',-172,755,18,1,0,6],['-+-++--++---++',-178,760,32,3,0,2],
 ['-+-++--++-+-+-',-188,751,18,2,8,-6],['-+-++--++-+-++',-196,753,20,2,8,-6]
]
const root='-+-++--++-'
for(let b=0;b<16;b++){const w=root+Array.from({length:4},(_,j)=>(b>>j&1)?'+':'-').join('');if(cases.filter(row=>w.startsWith(row[0])).length!==1)throw Error('certificate coverage')}
function close(c,H){
 let [word,ix,iy,id,r,ax,ay]=c;const x=BigInt(ix),y=BigInt(iy),d=BigInt(id)
 const radLo=floorSqrt(x*x+y*y),rad=radLo*radLo===x*x+y*y?radLo:radLo+1n,R=rad+d
 if(R>=900n)throw Error('outside stated range')
 const cross=[],pow=[1n];for(let j=0;j<=501;j++){if(j)pow[j]=pow[j-1]*D;const p=cross[j-1];cross[j]=j?[p[0]*x-p[1]*y,p[0]*y+p[1]*x]:[1n,0n]}
 const rpow=(base,j)=>up(S*base**BigInt(j),pow[j])
 const shift=j=>up(S*(R**BigInt(j)-rad**BigInt(j)),pow[j])
 const m=word.length,sign=[1n,...[...word].map(q=>q==='+'?1n:-1n)]
 let linear=0n,bound=0n
 for(let j=0;j<=m;j++){
  let U=0n,V=0n
  for(let t=j;t<=m;t++){const c=sign[t]*bin(t,j)*pow[m-(t-j)];U+=c*cross[t-j][0];V+=c*cross[t-j][1]}
  if(j===1)linear=hypotLo(U*d,V*d,pow[m+1]);else bound+=up(S*(abs(U)+abs(V))*d**BigInt(j),pow[m+j])
 }
 const L=6;let blk=0n
 for(let v=0;v<1<<(L-1);v++){
  let U=pow[L-1],V=0n
  for(let j=1;j<L;j++){const t=(v>>(j-1)&1?1n:-1n)*pow[L-1-j];U+=t*cross[j][0];V+=t*cross[j][1]}
  const b=hypotHi(U,V,pow[L-1]);if(b>blk)blk=b
 }
 for(let j=0;j<L;j++)blk+=shift(j)
 const tail=up(blk*R**BigInt(m+1)*pow[L],pow[m+1]*(pow[L]-R**BigInt(L)))
 const rouche=linear-bound-tail
 let f=0;while(!s[9*f+r])f++
 const acts=[];for(let j=1;j<=80;j++)if(s[9*(f+j)+r])acts.push(j)
 let drift=acts.reduce((v,j)=>v+shift(j),0n)+up(S*R**81n*D,pow[81]*(D-R))
 // Cover arbitrary signs beyond the proposed global horizon. Up to 500 use actual unsigned coefficients.
 let excess=0n
 for(let j=1;j<=500;j++){const n=9*(f+j)+r;if(n>H){excess+=up(S*(A[n]-BigInt(s[n%10080]))*R**BigInt(j),pow[j])}}
 // For all j>=501, A_{9(f+j)+r} <= (9(f+j)+r+1)^8. Consecutive geometric-weighted terms have ratio <= 9/10.
 const first=BigInt(9*(f+501)+r+1)
 if(R*(first+9n)**8n*10n>=9n*D*first**8n)throw Error('unsigned remainder ratio')
 excess+=up(10n*S*first**8n*R**501n,pow[501])
 drift+=excess
 let polygon=0n
 if(ax){
  let cost=0n;const u=BigInt(ax),v=BigInt(ay)
  for(const j of acts)cost+=up(S*abs(u*cross[j][0]+v*cross[j][1]),pow[j])
  polygon=S*u-cost-upmul(hypotHi(u,v,1n),drift)
 }else{
  const q=ay,den=pow[acts[q-1]];let lower=10000n*S
  for(let v=0;v<1<<q;v++){let u=den,w=0n;for(let i=0;i<q;i++){const j=acts[i],sg=(v>>i&1?1n:-1n)*(den/pow[j]);u+=sg*cross[j][0];w+=sg*cross[j][1]}const z=hypotLo(u,w,den);if(z<lower)lower=z}
  polygon=lower-acts.slice(q).reduce((v,j)=>v+rpow(rad,j),0n)-drift
 }
 const fmt=t=>Number(t*1000000n/S)/1000000
 return {word,center_milli:[ix,iy],radius_milli:id,residue:r,leading_index:f,rouche_lower:fmt(rouche),support_lower:fmt(polygon),positive:rouche>0n&&polygon>0n}
}
const H=1811
const leaves=cases.map(c=>close(c,H))
if(leaves.some(m=>!m.positive))throw Error('unclosed case '+JSON.stringify(leaves))
const output={original_degree:136,shifted_original_degree:145,record_row:record.rows[8],unextendable_prefix:root,universal_failure_through:H,official_shifted_failure_through:H+9,parity_block_length:s.length,parity_ones:4860,leaves}
console.log(JSON.stringify(output,null,2))
