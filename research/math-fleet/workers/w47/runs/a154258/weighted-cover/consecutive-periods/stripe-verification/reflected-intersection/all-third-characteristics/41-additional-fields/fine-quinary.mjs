import {readFileSync} from 'node:fs';
const db=JSON.parse(readFileSync('binary-masses.json','utf8')),t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}

function inspect(P,k,db,t55){
 const S=1n<<60n,fields=[3,7,23,5,11,41,P],F=fields.map(p=>fib(p,260)),L=[];
 for(const [h,g] of phases(k))for(let a=0;a<4;a++)for(let b=0;b<2;b++){
  const masks=[];for(let z=5;z<=6;z++){const p=fields[z],f=F[z],r=new Uint32Array(p);
   for(let i=a;i<20;i+=4)for(let j=b;j<10;j+=2){const x=(f[2*h+12*i]+f[2*g+12*j]**2)%p;r[x]|=1<<(5*(i%5)+j%5);}masks.push(r);}
  const raw=[];for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(F[z][2*h+12*a]+F[z][2*g+12*j]**2)%p));
  const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
  const W=Array.from({length:55},(_,w)=>{let m=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(F[z+3][2*h+12*i]+F[z+3][2*g+12*j]**2)%p!==w%p))m|=1<<(5*i+j);return m;});
  L.push({h,g,a,b,m0:masks[0],m1:masks[1],mask55:W,low});
 }
 const B=L.map((_,l)=>1n<<BigInt(l)),cache=new Map;
 function classify(mask){
  let old=cache.get(mask);if(old)return old;const open=[];
  for(let s=0;s<483;s++){let used=0,m=0;for(let l=0;l<128;l++)if(mask&B[l])used+=L[l].low[s];else m+=!!L[l].low[s];
   const beta=BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*S/4096n,live=beta-BigInt(used)*S/256n;
   if(live<=BigInt(Math.max(32,m))*S/1024n)open.push([s,used,m,String(live)]);
  }cache.set(mask,open);return open;
 }
 let total=0,passed=0,tests=0,passes=0;const leftover=[];const pairFail=[];
 for(let x=0;x<41;x++)for(let y=0;y<P;y++){let mask=0n;for(let l=0;l<128;l++){const v=L[l];if(pc(v.m0[x]|v.m1[y])>3)mask|=B[l];}
  const f=classify(mask);total+=483;passed+=483-f.length;if(!f.length)continue;const sigs=new Set(f.map(v=>v[0]));
  for(let w=0;w<55;w++){let m=0n;for(let l=0;l<128;l++){const v=L[l];if(pc((v.m0[x]|v.m1[y])&v.mask55[w])>t55[(6*v.h+v.g)*55+w]-3)m|=B[l];}
   const active=classify(m).filter(q=>sigs.has(q[0]));tests+=sigs.size;passes+=sigs.size-active.length;for(const row of active)leftover.push([x,y,w,String(m),...row]);}
 }
 let aa=S,bb=S;for(const [x,y,w,mask,s,used,m,l] of leftover){const live=BigInt(l);if(live-S/128n<aa)aa=live-S/128n;if(live-BigInt(m)*S/4096n<bb)bb=live-BigInt(m)*S/4096n;}
 return {P,k,total,passed,tests,passes,cache:cache.size,remaining:leftover,minimum:[String(aa),String(bb)]};
}
function terminal(row,db,t55){
 const [x,y,w,_mask,s]=row,F=[3,7,23,5,11,41,241,103681].map(p=>fib(p,260)),L=[],risk=new Set;
 for(const [h,g] of phases(0))for(let a=0;a<4;a++)for(let b=0;b<2;b++){
  let present=0,mask=0;const V=new Map;for(let i=a;i<20;i+=4)for(let j=b;j<10;j+=2){const y5=1<<(5*(i%5)+j%5);
   if([5,11].every((p,z)=>(F[z+3][2*h+12*i]+F[z+3][2*g+12*j]**2)%p!==w%p))present|=y5;
   if([[41,5,x],[241,6,y]].some(([p,z,v])=>(F[z][2*h+12*i]+F[z][2*g+12*j]**2)%p===v))mask|=y5;}
  for(let i=a;i<12;i+=4)for(let j=b;j<6;j+=2){const r=(F[7][2*h+12*i]+F[7][2*g+12*j]**2)%103681;V.set(r,(V.get(r)??0)+1);}
  let low=0;for(let j=b;j<4;j+=2)if([3,7,23].every((p,z)=>(F[z][2*h+12*a]+F[z][2*g+12*j]**2)%p!==[s%3,Math.floor(s/3)%7,Math.floor(s/21)][z]))low++;
  const Qok=pc(mask&present)<t55[(6*h+g)*55+w];
  for(const [r,n] of V)if(n>=3)risk.add(r);L.push({Qok,V,low});
 }
 risk.add(-1);const S=1n<<60n,beta=BigInt(db.survival[0])+BigInt(db.prefix[0][s]-1112)*S/4096n;let min=S,worst=null;
 for(const r of risk){let used=0;for(const l of L)if(!l.Qok||(l.V.get(r)??0)>=3)used+=l.low;const gap=beta-BigInt(used)*S/256n;if(gap<min){min=gap;worst=r;}}
 return [risk.size,String(min),worst];
}
const result=[];for(const p of [241,2161,20641])for(const k of [0,1]){const st=inspect(p,k,db,t55);if(st.total!==41*p*483||st.tests!==55*(st.total-st.passed))throw Error('case count');const final=[];if(st.remaining.length){if(p!==241||k!==0||st.minimum.some(t=>BigInt(t)<=0n))throw Error('uncovered range');for(const row of st.remaining){const chk=terminal(row,db,t55);if(BigInt(chk[1])<=0n)throw Error('unresolved terminal');final.push(chk);}}result.push({p,k,total:st.total,coarse_pass:st.passed,conditioned:st.tests,conditioned_pass:st.passes,remaining_margins:st.minimum,final});}console.log(JSON.stringify(result));
