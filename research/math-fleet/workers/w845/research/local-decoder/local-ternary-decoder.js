"use strict";
const T=10080,L=180;
function ordinary(modulus,length,skip=0) {
 const a=new Uint8Array(length);a[0]=1;
 for(let w=1;w<=9;w++)if(w!==skip)for(let n=w;n<length;n++)a[n]=(a[n]+a[n-w])%modulus;
 return a;
}
function prepare() {
 const u=ordinary(4,2*T+46),h=ordinary(2,2*T+46,1),p=ordinary(2,2*T+46);
 for(let i=0;i<=45;i++)if(u[i]!==u[i+2*T])throw Error("mod-four period");
 for(let i=0;i<=45;i++)if(p[i]!==p[i+T]||h[i]!==h[i+T])throw Error("binary periods");
 const col=Array.from({length:T},(_,n)=>{
   let z=0n;for(let j=0;j<44;j++)if(h[(n-j+T)%T])z|=1n<<BigInt(j);return z;
 });
 return{u,p,col,kernel:Array.from({length:9},(_,j)=>ordinary(2,L,j+1))};
}
function reduce(state,bit,cols,rhs) {
 let z=state,b=bit;
 for(let j=43;j>=0;j--)if(z>>BigInt(j)&1n){
   if(cols[j]!==undefined){z^=cols[j];b^=rhs[j];}
   else {cols[j]=z;rhs[j]=b;return 1;}
 }
 return b?-1:0;
}
function observability(t) {
 let min=T,max=0,worst=[],hist={};
 for(let a=0;a<T;a++){
   let rank=0,n=0;const cols=[],rhs=[];
   for(;n<T&&rank<44;n++)if(t.p[(a+n)%T]===0)rank+=reduce(t.col[(a+n)%T],0,cols,rhs);
   if(rank!==44)throw Error("unobservable phase");
   min=Math.min(min,n);if(n>max){max=n;worst=[];}if(n===max)worst.push(a);hist[n]=(hist[n]||0)+1;
 }
 return{min,max,worst,hist};
}
function parity(x) {let p=0;while(x){x&=x-1n;p^=1;}return p;}
function decode(start,raw,t) {
 const y=Uint8Array.from({length:L},(_,k)=>t.u[(start+k)%(2*T)]);
 for(let w=1;w<=9;w++)for(let n=Math.ceil(start/w)*w;n<start+L;n+=w){
   const sg=raw(w,n);if(sg!==1&&sg!==-1)throw Error("invalid raw sign");
   if(sg===-1)for(let j=n;j<start+L;j++)y[j-start]^=2*t.kernel[w-1][j-n];
 }
 let rank=0;const cols=[],rhs=[];
 for(let k=0;k<L;k++)if(t.p[(start+k)%T]===0){
   const r=reduce(t.col[(start+k)%T],y[k]>>1,cols,rhs);
   if(r<0)return null;rank+=r;
 }
 if(rank!==44)throw Error("window too short");
 let state=0n;for(let k=0;k<44;k++){
   if(rhs[k]^parity(cols[k]&state))state|=1n<<BigInt(k);
 }
 return Array.from(y,(z,k)=>{const r=z^(2*parity(t.col[(start+k)%T]&state));
   if(r===2)throw Error("uncorrected even site");return r===3?-1:r;});
}
function test(t) {
 const H=710,rows=Array.from({length:9},()=>[]),co=Array(H+1).fill(0n);co[0]=1n;
 for(let w=2;w<=9;w++){
   rows[w-1][0]=1;const old=co.slice();
   for(let n=w;n<=H;n+=w){let v=(Math.floor(n/w)*17+w*13)%19<9?1:-1;rows[w-1][n/w]=v;
     for(let j=n;j<=H;j++)co[j]+=BigInt(v)*old[j-n];}
 }
 const target=[];
 for(let n=0;n<=H;n++){
   target[n]=t.p[n]?(n%13<7?1:-1):0;
   let past=0n;for(let i=0;i<n;i++)past+=BigInt(rows[0][i])*co[n-i];
   const s=((BigInt(target[n])-past)%4n+4n)%4n;
   if(s!==1n&&s!==3n)throw Error("lifting parity");rows[0][n]=s===1n?1:-1;
 }
 const actual=Array(H+1).fill(0n);for(let i=0;i<=H;i++)for(let j=0;j<=H-i;j++)actual[i+j]+=BigInt(rows[0][i])*co[j];
 for(let n=0;n<=H;n++)if((actual[n]-BigInt(target[n]))%4n)throw Error("direct convolution");
 const starts=[0,1,44,140,257,400,531];
 for(let a of starts){const out=decode(a,(w,n)=>{if(n<a||n>=a+L||n%w)throw Error("out-of-window read");return rows[w-1][n/w];},t);
 if(!out||out.some((v,i)=>v!==target[a+i]))throw Error("decoder replay");}
 return{direct_degree:H,starts};
}
function geometric() {
 const T=10080,M=2*T,p=ordinary(2,M+80),u=ordinary(4,M+80),h=ordinary(2,M+80,1);
 const g=Array.from({length:9},(_,j)=>{let w=j+1,v=new Uint8Array(M+80);for(let n=w;n<v.length;n++)v[n]=v[n-w]^p[n-w];
 for(let n=0;n<45+w;n++)if(v[n]!==v[n+T])throw Error("ratio period");return v;});
 const col=Array(M);for(let n=0;n<M;n++){let z=0n;for(let i=0;i<44;i++)if(h[(n-i+T)%T])z|=1n<<BigInt(i);
 for(let i=0;i<9;i++)if(g[i][n])z|=1n<<BigInt(44+i);col[n]=z;}
 const ends=[],worst=[];let max=-1,maxPh=[];
 for(let a=0;a<M;a++){const piv=Array(53),rhs=[];let len=0;
 for(;len<M;len++){let n=(a+len)%M;if(p[n])continue;let z=col[n],b=u[n]>>1;
 for(let i=52;i>=0;i--)if(z>>BigInt(i)&1n){if(piv[i]){z^=piv[i];b^=rhs[i];}else{piv[i]=z;rhs[i]=b;z=-1n;break;}}
 if(z===0n&&b)break;}
 if(len>max){max=len;maxPh=[];}if(len===max)maxPh.push(a);ends.push(a+len);}
 const f=s=>M*Math.floor(s/M)+ends[s%M]+1,seen=new Map,chain=[];let n=0;while(!seen.has(n%M)){seen.set(n%M,[chain.length,n]);chain.push(n);n=f(n);}const [a,start]=seen.get(n%M);
 return{max,maxPh,cycleStart:start%M,cycles:chain.length-a,periods:(n-start)/M,ends};
}
function cofactorPeriods(){
 const periods=[];
 for(let w=1;w<=9;w++){
   let d=[1];for(let v=1;v<=9;v++)if(v!==w){const b=Array(d.length+v).fill(0);for(let i=0;i<d.length;i++){b[i]^=d[i];b[i+v]^=d[i];}d=b;}
   const m=d.length-1,mask=(1n<<BigInt(m))-1n;let poly=0n;for(let i=0;i<m;i++)poly|=BigInt(d[i])<<BigInt(i);
   let x=1n,period=0;do{const lead=x>>BigInt(m-1);x=(x<<1n)&mask;if(lead)x^=poly;period++;if(period>10080)throw Error("period");}while(x!==1n);
   periods.push(period);
 }return periods;
}
function main(){
 const t=prepare(),g=geometric();if(decode(0,()=>1,t)!==null)throw Error("unobserved contradiction");
 return{observable:observability(t),single_impulse_periods:cofactorPeriods(),geometric:{max:g.max,worst:g.maxPh,packing_phase:g.cycleStart,packing_intervals:g.cycles,packing_periods:g.periods},test:test(t)};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(main(),null,2));
