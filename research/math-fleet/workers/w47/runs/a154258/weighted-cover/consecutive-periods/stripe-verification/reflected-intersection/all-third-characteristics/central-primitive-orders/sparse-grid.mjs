import {readFileSync} from 'node:fs';const db=JSON.parse(readFileSync('binary-masses.json','utf8'));let Pleft,Pmixed=181;
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const fLeft=fib(Pleft,132),fMixed=fib(Pmixed,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:Pmixed},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(fMixed[2*h+12*i]+fMixed[2*g+12*j]**2)%Pmixed][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
 R.push(tab);for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const q=Pleft===107?3:5,m=new Uint32Array(Pleft);for(let i=a;i<2*q;i+=2)for(let j=b;j<2*q;j+=2)m[(fLeft[2*h+12*i]+fLeft[2*g+12*j]**2)%Pleft]|=1<<(q*(i%q)+j%q);
 const raw=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(fs[z][2*h+12*i]+fs[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:55},(_,w)=>{let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(fs[z+3][2*h+12*i]+fs[z+3][2*g+12*j]**2)%p!==w%p))mask|=1<<(5*i+j);return mask;});
 labels.push({h,g,m,low,W,phase:R.length-1});}
 }return {R,labels};}

function sparse(p,T,k){const P=BigInt(p),o=T/(function gcd(a,b){return b?gcd(b,a%b):a;})(T,12),L=o%2===0?o:2*o,F=[0n,1n];if(L%15)throw Error('show period');while(F.length<12*L+12)F.push((F.at(-1)+F.at(-2))%P);
 let max=0,howmany=0,hi=0;for(const [h,g] of phases(k))for(let a=0;a<2;a++)for(let b=0;b<2;b++){const masks=new Map;for(let i=a;i<L;i+=2)for(let j=b;j<L;j+=2){const r=(F[2*h+12*i]+F[2*g+12*j]**2n)%P,key=25*(3*(i%3)+j%3)+5*(i%5)+j%5;if(!masks.has(r))masks.set(r,new Set);masks.get(r).add(key);}
 for(const v of masks.values()){if(v.size>max)max=v.size;howmany+=v.size>2;hi+=v.size>1;}}return {p:String(p),T,k,max,masks_above_two:howmany,masks_above_one:hi};}

function strong(k,p){
 Pleft=p;const {labels}=grids(k),S=1n<<60n;let gap=S,abs=S,q=p===41?2:1;
 for(let r=0;r<p;r++)for(let s=0;s<483;s++){let used=0,m=0;for(const l of labels){if(pc(l.m[r])>q)used+=l.low[s];else m+=!!l.low[s];}
 const be=BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*S/4096n,live=be-BigInt(used)*S/256n,margin=live-BigInt(Math.max(32,m))*S/1024n;if(margin<gap)gap=margin;if(live<abs)abs=live;}
 if(gap<=0n)throw Error('binary');return [p,k,String(gap),String(abs)];
}
const results={binary:[],sparse:[]};for(const p of [41,107])for(const k of [0,1])results.binary.push(strong(k,p));for(const [p,T]of [['109441',180],['10783342081',360]])for(const k of [0,1]){const r=sparse(p,T,k);if(r.max>2)throw Error('too many deleted first-digit cells');results.sparse.push(r);}console.log(JSON.stringify(results));

