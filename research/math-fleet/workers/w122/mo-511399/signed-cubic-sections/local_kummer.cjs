'use strict';
function phases(seed,m){
  let [t,s]=seed.map(v=>v%m);const a=t,b=s,out=[];
  do {out.push([t,s]);[t,s]=[(1057*t+184*s+736)%m,(6072*t+1057*s+4232)%m]}while(t!==a||s!==b);
  return out;
}
function complete(a,b,c){
  const u=[a,b,c];const missing=u.reduce((v,x)=>v+(x<0),0);
  if(missing===0)return (a^b^c)===0?u:null;
  if(missing===1){const i=u.indexOf(-1);u[i]=u[(i+1)%3]^u[(i+2)%3]}
  return u;
}
function solve(k,seed){
 const m=2**k,mask=m-1;
 const ch=new Int8Array(m).fill(-1);
 for(let n=1;n<m;n++){let v=0,x=n;while(x%2===0){v++;x/=2}if(v<=k-3)ch[n]=((v&1)<<2)|((x%8-1)>>1)}
 const cache=new Map();
 function bits(v){
   if(!v)return 0n;const key=((v[0]+1)*9+v[1]+1)*9+v[2]+1;
   if(cache.has(key))return cache.get(key);
   let z=0n;for(let a=0;a<8;a++)for(let b=0;b<8;b++)
     if((v[0]<0||a===v[0])&&(v[1]<0||b===v[1])&&(v[2]<0||(a^b)===v[2]))z|=1n<<BigInt(8*a+b);
   cache.set(key,z);return z;
 }
 const admitted=Array.from({length:16},()=>[]),seq=phases(seed,2*m);
 for(let h=0;h<seq.length;h++){
   const [t,s]=seq[h],b=(12*t+7)&mask,c=(12*t*t+19*t+8)&mask,A=(b*c)&mask;
   function at(u){return complete(ch[(u+b)&mask],ch[(u+c)&mask],ch[(u+A)&mask])}
   const r=ch[(c-b)&mask],w=ch[(A-b)&mask];
   const base=[at(0),at((A*((4*t+1)&mask))&mask),at((A*(((21*t+13+3*s)/2)&mask))&mask),complete(r>=0&&w>=0?r^w:-1,r,w)];
   if(base.some(v=>!v))throw Error('Inconsistent marked class');
   let available=0n;
   for(let x=0;x<m;x++)available|=bits(at(A*x&mask));
   for(let code=0;code<16;code++){
     let v=[0,0,0];for(let i=0;i<4;i++)if(code&(1<<i))v=v.map((z,j)=>z<0||base[i][j]<0?-1:z^base[i][j]);
     if(available&bits(complete(...v)))admitted[code].push(h);
   }
 }
 return {k,seed,period:seq.length,classes:admitted.map(x=>x.length),possible:admitted.map((x,i)=>x.length?i:-1).filter(x=>x>=0)};
}
if(typeof module!=='undefined'&&require.main===module)for(const seed of [[4,27],[47,274]])for(const k of [6,8,10,12])console.log(JSON.stringify(solve(k,seed)));
