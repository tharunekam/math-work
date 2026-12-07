import {readFileSync} from 'node:fs';const data=JSON.parse(readFileSync('binary-masses.json','utf8')),t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}


function twoTern(k,db){
 const ps=[3,7,23,17,19,107,103681],F=ps.map(p=>fib(p,165)),S=1n<<60n,L=[];
 for(const [h,g] of phases(k))for(let a=0;a<4;a++)for(let b=0;b<2;b++){
 const mask=[];for(const z of [5,6]){const p=ps[z],arr=new Uint16Array(p);for(let i=a;i<12;i+=4)for(let j=b;j<6;j+=2)arr[(F[z][2*h+12*i]+F[z][2*g+12*j]**2)%p]|=1<<(3*(i%3)+j%3);mask.push(arr);}
 const bs=[];for(let j=b;j<4;j+=2)bs.push([3,7,23].map((p,z)=>(F[z][2*h+12*a]+F[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>bs.filter(v=>v[0]!==s%3&&v[1]!==Math.floor(s/3)%7&&v[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:323},(_,w)=>{let t=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)if([17,19].every((p,z)=>(F[z+3][2*h+12*i]+F[z+3][2*g+12*j]**2)%p!==w%p))t|=1<<(3*i+j);return t;});L.push({M:mask,low,W});}
 const reps=new Map;for(let y=0;y<103681;y++){const key=L.map(v=>v.M[1][y]).join(',');if(!reps.has(key))reps.set(key,[y,0]);reps.get(key)[1]++;}
 const B=L.map((_,l)=>1n<<BigInt(l)),cache=new Map;
 function fail(mask){if(!cache.has(mask)){const u=[];for(let s=0;s<483;s++){let used=0,m=0;for(let l=0;l<128;l++)if(mask&B[l])used+=L[l].low[s];else m+=!!L[l].low[s];const beta=BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*S/4096n,live=beta-BigInt(used)*S/256n;if(live<=BigInt(Math.max(32,m))*S/1024n)u.push([s,used,m,String(live)]);}cache.set(mask,u);}return cache.get(mask);}
 let first=0,test=0,passed=0;const left=[];
 for(let x=0;x<107;x++)for(const [y,num] of reps.values()){let m=0n;for(let l=0;l<128;l++){const v=L[l];if(pc(v.M[0][x]|v.M[1][y])>1)m|=B[l];}
 const lost=fail(m);if(!lost.length)continue;first+=num*lost.length;const sigs=new Set(lost.map(v=>v[0]));
 for(let w=0;w<323;w++){let n=0n;for(let l=0;l<128;l++){const v=L[l];if(pc((v.M[0][x]|v.M[1][y])&v.W[w])>1)n|=B[l];}
 let z=fail(n).filter(v=>sigs.has(v[0]));test+=num*sigs.size;passed+=num*(sigs.size-z.length);for(const [s,used,m,live]of z)left.push([x,y,num,w,s,used,m,live]);}
 }
 let mi=S,mj=S;for(const [x,y,num,w,s,used,m,live]of left){const t=BigInt(live);if(t-S/128n<mi)mi=t-S/128n;if(t-BigInt(m)*S/4096n<mj)mj=t-BigInt(m)*S/4096n;}
 return {k,total:107*103681*483,reps:reps.size,first,test,passed,remaining:left,weak:[String(mi),String(mj)]};
}
const out=[];for(const k of [0,1]){const q=twoTern(k,data);if(q.total!==107*103681*483||q.test!==323*q.first||q.weak.some(x=>BigInt(x)<=0n))throw Error('coverage');out.push([k,q.total,q.reps,q.first,q.test,q.passed,q.remaining.length,q.weak]);}console.log(JSON.stringify(out));
