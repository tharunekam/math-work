import {readFileSync} from 'node:fs';const data=JSON.parse(readFileSync('binary-masses.json','utf8')),t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}

function inspect(Pleft,P,k,db,t55){
 const S=1n<<60n,fields=[3,7,23,5,11,Pleft,P],F=fields.map(p=>fib(p,260)),L=[];
 for(const [h,g] of phases(k))for(let a=0;a<4;a++)for(let b=0;b<2;b++){
  const masks=[];for(let z=5;z<=6;z++){const p=fields[z],f=F[z],r=new Uint32Array(p);
   const q=z===5?3:5;for(let i=a;i<4*q;i+=4)for(let j=b;j<2*q;j+=2){const x=(f[2*h+12*i]+f[2*g+12*j]**2)%p;r[x]|=1<<(q*(i%q)+j%q);}masks.push(r);}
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
 const first=new Map,second=new Map;
 for(let x=0;x<Pleft;x++){let m=0n;for(let l=0;l<128;l++)if(pc(L[l].m0[x])>1)m|=B[l];first.set(m,(first.get(m)??0)+1);}
 for(let y=0;y<P;y++){let m=0n;for(let l=0;l<128;l++)if(pc(L[l].m1[y])>3)m|=B[l];if(!second.has(m))second.set(m,[]);second.get(m).push(y);}
 let total=0,passed=0,tests=0,passes=0;const leftover=[];
 for(const [absent,n] of first)for(const [deny,ys]of second){const coarse=classify(absent|deny);total+=483*n*ys.length;passed+=(483-coarse.length)*n*ys.length;if(!coarse.length)continue;
 const ss=new Set(coarse.map(v=>v[0]));for(const y of ys)for(let w=0;w<55;w++){let mask=absent;for(let l=0;l<128;l++){const v=L[l];if(pc(v.m1[y]&v.mask55[w])>t55[(6*v.h+v.g)*55+w]-3)mask|=B[l];}
 const active=classify(mask).filter(q=>ss.has(q[0]));tests+=n*ss.size;passes+=n*(ss.size-active.length);for(const row of active)leftover.push([0,y,w,String(mask),...row]);}}
 let aa=S,bb=S;for(const [x,y,w,mask,s,used,m,l] of leftover){const live=BigInt(l);if(live-S/128n<aa)aa=live-S/128n;if(live-BigInt(m)*S/4096n<bb)bb=live-BigInt(m)*S/4096n;}
 return {P,k,total,passed,tests,passes,cache:cache.size,remaining:leftover,minimum:[String(aa),String(bb)]};
}
const out=[];for(const p of [41,241,2161,2521])for(const k of [0,1]){const z=inspect(103681,p,k,data,t55);if(z.total!==103681*p*483||z.tests!==55*(z.total-z.passed)||z.remaining.length&&(p!==41||z.minimum.some(t=>BigInt(t)<=0n)))throw Error('coverage');out.push([p,k,z.total,z.passed,z.tests,z.passes,z.remaining.length,z.minimum]);}console.log(JSON.stringify(out));
