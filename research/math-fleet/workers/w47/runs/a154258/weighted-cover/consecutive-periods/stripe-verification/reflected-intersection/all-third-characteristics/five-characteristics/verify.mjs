import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync('binary-masses.json','utf8'));
const t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
let Pleft,Pmixed,mode;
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
function quinaryEdge(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(tAllowed>>a&1)for(let b=0;b<a;b++)if(tAllowed>>b&1){if(pc((mat[a]|mat[b]|row)&allowed)<=maxHit)continue;
 if(bad[a]&bad[b])return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function ternaryEdge(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const sz=3-pc(row);if(sz<2)return false;const available=511&~row;const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(available>>a&1)for(let b=0;b<a;b++)if(available>>b&1){if(pc((mat[a]|mat[b])&allowed)<=maxHit)continue;
 if(sz===2||(bad[a]&bad[b]))return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function ternarySafe(mat,row,maxHit,allowed=33554431){
 if(pc(row)>1)return false;
 let bad=0;for(let y=0;y<25;y++)if(allowed>>y&1){let m=row;for(let d=0;d<9;d++)if(mat[d]>>y&1)m|=1<<d;
 if(pc(m)>1)bad++;}
 return bad <= maxHit+2;
}
function guaranteed(mat,row,maxHit,allowed=33554431){return Pleft===107?(mode==='ternary'?ternarySafe:ternaryEdge)(mat,row,maxHit,allowed):quinaryEdge(mat,row,maxHit,allowed);}
function simple(k,data){
 const {R,labels}=grids(k),S=1n<<60n,flags=new Map;
 const good=labels.map((l,t)=>{const by=new Map;for(const u of l.m)if(!by.has(u)){const row=new Uint8Array(Pmixed);for(let r=0;r<Pmixed;r++)row[r]=!guaranteed(R[l.phase][r],u,3);by.set(u,row);}return by;});
 let total=0,pass=0,term=0;
 for(let p=0;p<Pleft;p++){const rows=labels.map((l,t)=>good[t].get(l.m[p]));
   for(let r=0;r<Pmixed;r++){let m0=0,m1=0;for(let t=0;t<32;t++){m0|=rows[t][r]<<t;m1|=rows[32+t][r]<<t;}const key=(m0>>>0)+','+(m1>>>0);let item=flags.get(key);
    if(item===undefined){const mask=BigInt(m0>>>0)+(BigInt(m1>>>0)<<32n),failing=[];for(let sig=0;sig<483;sig++){let used=0,m=0;for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)used+=labels[j].low[sig];else if(labels[j].low[sig])m++;
      const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][sig]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(Math.max(32,m))*S/1024n;if(gap<=0n)failing.push(sig);}
     item={mask,failing,pairs:[]};flags.set(key,item);}
    total+=483;pass+=483-item.failing.length;if(item.failing.length)item.pairs.push([p,r]);
   }}
 const unresolved=[];for(const {mask,failing,pairs} of flags.values())for(const sig of failing)unresolved.push([String(mask),sig,pairs]);
 return {total,pass,masks:flags.size,term:unresolved.length,unresolved};
}
function refine(k,data,t55,lo,hi,original){
 const {R,labels}=grids(k), by=new Map;
 for(const [mask,sig,choices] of original)for(const pair of choices){const key=pair.join(',');if(!by.has(key))by.set(key,[]);by.get(key).push(sig);}
 const all=[...by],S=1n<<60n, open=[];let tests=0,passes=0,min=S,gaps=new Map;
 for(const [key,sigs] of all.slice(lo,hi)){const [p,r]=key.split(',').map(Number),masks=new Map;
  for(let w=0;w<55;w++){let v=0n;for(let j=0;j<64;j++){const l=labels[j],support=t55[(6*l.h+l.g)*55+w];if(!guaranteed(R[l.phase][r],l.m[p],support-3,l.W[w]))v|=1n<<BigInt(j);}
   let a=masks.get(v);if(!a){a=[];masks.set(v,a);}a.push(w);}
  for(const [mask,ws] of masks){let B=[];for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)B.push(j);
    for(const sig of sigs){let used=0,m=0;for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)used+=labels[j].low[sig];else if(labels[j].low[sig])m++;
    const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][sig]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(Math.max(32,m))*S/1024n;tests+=ws.length;
    if(gap<min)min=gap;if(gap>0n){passes+=ws.length;continue;}open.push([p,r,sig,ws,String(mask),used,m]);}
  }
 }
 return {n:all.length,tests,passes,min:String(min),open};
}
function columnAudit(){const a=[];for(let k=0;k<2;k++){const {R}=grids(k);let max=0;for(const phase of R)for(const mat of phase){let high=0;for(let y=0;y<25;y++){let n=0;for(const row of mat)n+=row>>y&1;if(n>=2)high++;}if(high>max)max=high;}if(max>2)throw Error('high column count');a.push(max);}return a;}
function small(d,k,remaining){const {labels}=grids(k);const F=[3,7,23].map(p=>fib(p,121));const Qs=[[241,5],[2161,5],[103681,3]];const all=[];const H=1n<<60n;let count=0,pass=0,min=H;
 for(const [p,q] of Qs){const f=fib(p,12*4*q+12);const risk=new Map;
 for(let l=0;l<labels.length;l++){const [h,g,a,b]=[labels[l].h,labels[l].g,(l%4)>>1,l%2];for(let u=a;u<4;u+=2){const by=new Map;
 for(let i=u;i<4*q;i+=4)for(let j=b;j<2*q;j+=2){const r=(f[2*h+12*i]+f[2*g+12*j]**2)%p;by.set(r,(by.get(r)??0)+1);}
 for(const [r,n] of by)if(n>=(q===3?2:3)){if(!risk.has(r))risk.set(r,[]);risk.get(r).push([l,h,g,u,b]);}
 }}
 for(const [r,rr] of risk){if(rr.length<=1)continue;
 for(const [r41,r181,s,ws,mask,used,m] of remaining){const orig=BigInt(mask);let allowed=0;
 for(const [l,h,g,u,b] of rr)if(!(orig>>BigInt(l)&1n))for(let v=b;v<4;v+=2){const rv=[s%3,Math.floor(s/3)%7,Math.floor(s/21)];if([3,7,23].every((pr,z)=>(F[z][2*h+12*u]+F[z][2*g+12*v]**2)%pr!==rv[z]))allowed++;}
 const beta=BigInt(d.survival[k])+BigInt(d.prefix[k][s]-1112)*H/4096n;const gap=beta-BigInt(used+allowed)*H/256n;
 if(gap<min)min=gap;count+=ws.length;if(gap>0n){pass+=ws.length;continue;}all.push([r41,r181,s,ws,p,r,mask,used,allowed]);}
 }}return {count,pass,min:String(min),all};}
function directFinite(d,k,input,t55){const G=grids(k),S=1n<<60n,fs=[3,7,23].map(p=>fib(p,90)),out=[];let min=S,ok=0,total=0;const cache=new Map;
 for(const [r41,r181,s,ws,p,r] of input){const q=p===103681?3:5;
  const f=fib(p,12*4*q+12);
  for(const w of ws){let bad=0;for(let l=0;l<64;l++){const c=G.labels[l],{h,g}=c,a=(l%4)>>1,b=l%2;
   for(let x=a;x<4;x+=2){let mask=0;for(let i=x;i<4*q;i+=4)for(let j=b;j<2*q;j+=2)if((f[2*h+12*i]+f[2*g+12*j]**2)%p===r)mask|=1<<(q*(i%q)+j%q);
    const tq=(q===3?mask:0)|c.m[r41],qu=(q===5?mask:0),ua=c.W[w]&~qu,nT=3-pc(tq),nQ=t55[(6*h+g)*55+w]-pc(qu&c.W[w]);let danger=nT<=0||nQ<=0;
    const ar=G.R[c.phase][r181];if(!danger)for(let z=1;z<512;z++)if(!(tq&z)&&pc(z)===nT){let common=ua;for(let j=0;j<9&&common;j++)if(z>>j&1)common&=ar[j];if(pc(common)>=nQ){danger=true;break;}}
    if(danger){const vv=[s%3,Math.floor(s/3)%7,Math.floor(s/21)];for(let y=b;y<4;y+=2)if([3,7,23].every((pr,n)=>(fs[n][2*h+12*x]+fs[n][2*g+12*y]**2)%pr!==vv[n]))bad++;}
   }}
   const beta=BigInt(d.survival[k])+BigInt(d.prefix[k][s]-1112)*S/4096n,gap=beta-BigInt(bad)*S/256n;
   total++;if(gap<min)min=gap;if(gap>0n)ok++;else out.push([r41,r181,s,w,p,r,bad]);
 }}return {total,ok,min:String(min),out};}
const results=[];
for(Pleft of [107,2521])for(Pmixed of [181,541])for(let k=0;k<2;k++){
 mode='rectangle';const b=simple(k,data),r=refine(k,data,t55,0,1e6,b.unresolved),S=1n<<60n;
 if(b.total!==Pleft*Pmixed*483||r.tests!==55*(b.total-b.pass))throw Error('incomplete cases');
 let m1=S,m2=S;for(const [,,s,,,used,m] of r.open){const raw=BigInt(data.survival[k])+BigInt(data.prefix[k][s]-1112)*S/4096n-BigInt(used)*S/256n;
 const a=raw-S/128n,b=raw-BigInt(m)*S/4096n;if(a<m1)m1=a;if(b<m2)m2=b;}
 if(m1<=0n||m2<=0n)throw Error('large-order binary mass');
 let terminal=null;if(r.open.length){if(Pleft!==107)throw Error('unexpected remaining quinary cases');const f=small(data,k,r.open),t=directFinite(data,k,f.all,t55);if(t.out.length)throw Error('terminal counterexample');terminal=[f.count,f.pass,f.all.length,t.total,t.ok,t.min];}
 let extra=null;if(Pleft===107){mode='ternary';const t=simple(k,data);if(t.total!==t.pass)throw Error('order-nine test');extra=[t.total,t.pass,t.masks];}
 results.push({left:Pleft,mixed:Pmixed,parity:k,coarse:[b.total,b.pass,b.masks,b.term],conditioned:[r.tests,r.passes,r.open.length],remaining_margins:[String(m1),String(m2)],terminal,order_nine:extra});
}
console.log(JSON.stringify(results));
